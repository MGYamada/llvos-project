# Regression tests for archived v0.1.4 semantics and offline device fixtures.
# The driver, linker, runtimes and programs in this directory are never
# installed or selected by a public command.
set(tool_bin "${CMAKE_CURRENT_BINARY_DIR}/bin")
file(MAKE_DIRECTORY "${tool_bin}")
file(GENERATE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/llvos.llvm"
  CONTENT "${LLVM_BINDIR}\n${host_cc}\n${MPIEXEC_EXECUTABLE}\n${LLVM_CONFIG}\n")
add_custom_target(model_cli
  COMMAND "${LAKE}" build llvos_model_tests
  WORKING_DIRECTORY "${CMAKE_SOURCE_DIR}" VERBATIM)
add_dependencies(model_cli llvos)

add_library(llvos_runtime STATIC
  native/EmbeddedMain.cpp native/DefaultPolicy.c native/Launch.cpp native/Jit.cpp "${CMAKE_SOURCE_DIR}/native/ObjectCache.cpp"
  native/Runtime.cpp native/Control.cpp native/Memory.cpp native/Slice.cpp native/Mpi.cpp native/RankTrace.cpp)
target_compile_features(llvos_runtime PRIVATE cxx_std_17)
target_compile_options(llvos_runtime PRIVATE -Wall -Wextra)
# Invalidate generated code across local rebuilds as well as releases.
# The emitted IR itself is always included separately in each cache key.
set(generator_inputs "${PROJECT_VERSION}")
foreach(file Jit.cpp Runtime.hpp Policy.hpp)
  set(path "${CMAKE_CURRENT_SOURCE_DIR}/native/${file}")
  set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${path}")
  file(SHA256 "${path}" checksum)
  string(APPEND generator_inputs ":${checksum}")
endforeach()
string(SHA256 generator_id "${generator_inputs}")
target_compile_definitions(llvos_runtime PRIVATE LLVOS_GENERATOR_ID="${generator_id}")
target_include_directories(llvos_runtime SYSTEM PRIVATE "${LLVM_INCLUDES}" "${LEAN_PREFIX}/include")
target_link_libraries(llvos_runtime PRIVATE MPI::MPI_C)
target_include_directories(llvos_runtime PRIVATE "${CMAKE_SOURCE_DIR}/native")
set(run_flags "$<TARGET_FILE:llvos_runtime>" ${llo1_flags})
set(flags "${leanc}" ${run_flags})
list(JOIN flags "\n" link_file)
file(GENERATE OUTPUT "${CMAKE_CURRENT_BINARY_DIR}/llvos.link" CONTENT "${link_file}\n")

add_library(llvos_input OBJECT native/Bitcode.cpp native/ToolInput.cpp)
add_executable(model_driver native/Driver.cpp native/Options.cpp $<TARGET_OBJECTS:llvos_command>)
set_target_properties(model_driver PROPERTIES OUTPUT_NAME llvos-driver RUNTIME_OUTPUT_DIRECTORY "${tool_bin}")
add_library(llvos_tool OBJECT native/Tool.cpp native/Link.cpp native/Options.cpp)
add_library(llvos_run OBJECT native/Run.cpp)
foreach(target llvos_input model_driver llvos_tool llvos_run)
  target_compile_features(${target} PRIVATE cxx_std_17)
  target_compile_options(${target} PRIVATE -Wall -Wextra)
  target_include_directories(${target} SYSTEM PRIVATE "${LLVM_INCLUDES}" "${LEAN_PREFIX}/include")
endforeach()
target_compile_definitions(llvos_input PRIVATE LLVOS_LLVM_BIN="${LLVM_BINDIR}")
target_compile_definitions(model_driver PRIVATE
  LLVOS_VERSION="${PROJECT_VERSION}" LLVOS_LLVM_VERSION="${LLVM_VERSION}")
set(driver_flags ${flags})
list(REMOVE_ITEM driver_flags "$<TARGET_FILE:llvos_runtime>" ${MPI_C_LIBRARIES} ${mpi_link_flags})
list(POP_FRONT driver_flags leanc)
add_custom_command(OUTPUT "${tool_bin}/llvos-tool"
  COMMAND "${leanc}" $<TARGET_OBJECTS:llvos_tool> $<TARGET_OBJECTS:llvos_command>
    $<TARGET_OBJECTS:llvos_input> ${driver_flags} -o "${tool_bin}/llvos-tool"
  DEPENDS llvos llvos_command llvos_tool llvos_input $<TARGET_OBJECTS:llvos_tool>
    $<TARGET_OBJECTS:llvos_command> $<TARGET_OBJECTS:llvos_input> ${lean_archives}
  COMMAND_EXPAND_LISTS VERBATIM)
add_custom_command(OUTPUT "${tool_bin}/llvos-run"
  COMMAND "${leanc}" $<TARGET_OBJECTS:llvos_run> $<TARGET_OBJECTS:llvos_input>
    ${run_flags} -o "${tool_bin}/llvos-run"
  DEPENDS llvos llvos_runtime llvos_run llvos_input $<TARGET_OBJECTS:llvos_run>
    $<TARGET_OBJECTS:llvos_input> ${lean_archives}
  COMMAND_EXPAND_LISTS VERBATIM)
add_custom_target(model_tools ALL DEPENDS model_cli model_driver "${tool_bin}/llvos-tool" "${tool_bin}/llvos-run")
set(lean_cli "${CMAKE_SOURCE_DIR}/.lake/build/bin/llvos_model_tests")
add_custom_command(TARGET model_tools POST_BUILD
  COMMAND "${CMAKE_COMMAND}" -E create_symlink "${lean_cli}" "${tool_bin}/llvos-cli" VERBATIM)
foreach(tool llvos llvos-as llvos-dis llvos-opt llvos-lli llvos-link)
  add_custom_command(TARGET model_tools POST_BUILD
    COMMAND "${CMAKE_COMMAND}" -E create_symlink llvos-driver "${tool_bin}/${tool}" VERBATIM)
endforeach()

# Only an explicit PATH selection should shadow the system LLVM tools.
set(compat_bin "${CMAKE_CURRENT_BINARY_DIR}/compat/bin")
file(MAKE_DIRECTORY "${compat_bin}")
foreach(tool llvm-as llvm-dis opt lli)
  # Remove only the links made by older builds in this build tree.
  if(IS_SYMLINK "${tool_bin}/${tool}")
    file(READ_SYMLINK "${tool_bin}/${tool}" old_target)
    if(old_target STREQUAL "llvos-driver")
      file(REMOVE "${tool_bin}/${tool}")
    endif()
  endif()
  add_custom_command(TARGET model_tools POST_BUILD
    COMMAND "${CMAKE_COMMAND}" -E create_symlink ../../bin/llvos-driver "${compat_bin}/${tool}" VERBATIM)
endforeach()

foreach(suite distributed_bitcode)
  add_test(NAME ${suite} COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/${suite}.py" "${tool_bin}" "${LLVM_BINDIR}")
  set_tests_properties(${suite} PROPERTIES TIMEOUT 180)
endforeach()
foreach(suite lli_distributed boot_args inspection link_workers device_plan targets
              parameters jit_cache policies)
  add_test(NAME ${suite} COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/${suite}.py" "${tool_bin}" "${LLVM_BINDIR}"
    "${MPIEXEC_EXECUTABLE}")
  set_tests_properties(${suite} PROPERTIES TIMEOUT 360)
endforeach()
add_test(NAME llvm_worker COMMAND "${Python3_EXECUTABLE}" -B
  "${CMAKE_SOURCE_DIR}/tests/llvm_worker.py" "${MPIEXEC_EXECUTABLE}"
  "${CMAKE_CURRENT_BINARY_DIR}/llvos.link" "${LLVM_BINDIR}/llvm-as")
set_tests_properties(llvm_worker PROPERTIES TIMEOUT 240)
add_library(llvos_control_probe OBJECT ../control_probe.c)
target_link_libraries(llvos_control_probe PRIVATE MPI::MPI_C)
target_compile_options(llvos_control_probe PRIVATE -Wall -Wextra)
add_test(NAME control COMMAND "${Python3_EXECUTABLE}" -B
  "${CMAKE_SOURCE_DIR}/tests/control.py" "${MPIEXEC_EXECUTABLE}"
  "${CMAKE_CURRENT_BINARY_DIR}/llvos.link" "${LLVM_BINDIR}/llvm-as" "$<TARGET_OBJECTS:llvos_control_probe>")
set_tests_properties(control PROPERTIES TIMEOUT 360)
add_test(NAME native COMMAND "${Python3_EXECUTABLE}" "${CMAKE_SOURCE_DIR}/tests/native.py"
  --mpiexec "${MPIEXEC_EXECUTABLE}" --llvm-as "${LLVM_BINDIR}/llvm-as"
  --config "${CMAKE_CURRENT_BINARY_DIR}/llvos.link")
set_tests_properties(native PROPERTIES TIMEOUT 600)
add_test(NAME launch COMMAND "${Python3_EXECUTABLE}" -B
  "${CMAKE_SOURCE_DIR}/tests/launch.py" "${MPIEXEC_EXECUTABLE}" "${CMAKE_CURRENT_BINARY_DIR}/llvos.link")
set_tests_properties(launch PROPERTIES TIMEOUT 180)
foreach(suite IN ITEMS shards stdout field_add life shard_ops stencil slices)
  add_test(NAME ${suite} COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/${suite}.py" "${MPIEXEC_EXECUTABLE}" "${CMAKE_CURRENT_BINARY_DIR}/llvos.link")
  set_tests_properties(${suite} PROPERTIES TIMEOUT 240)
endforeach()
add_test(NAME floating COMMAND "${Python3_EXECUTABLE}" -B
  "${CMAKE_SOURCE_DIR}/tests/floating.py" "${MPIEXEC_EXECUTABLE}" "${CMAKE_CURRENT_BINARY_DIR}/llvos.link"
  "${LLVM_BINDIR}/llvm-as")
set_tests_properties(floating PROPERTIES TIMEOUT 300)
add_test(NAME grid COMMAND "${Python3_EXECUTABLE}" -B
  "${CMAKE_SOURCE_DIR}/tests/grid.py" "${MPIEXEC_EXECUTABLE}" "${CMAKE_CURRENT_BINARY_DIR}/llvos.link")
set_tests_properties(grid PROPERTIES TIMEOUT 240)
# Each PMPI probe is linked only into its own test executable.
add_library(llvos_mpi_probe OBJECT ../mpi_probe.c)
target_link_libraries(llvos_mpi_probe PRIVATE MPI::MPI_C)
target_compile_options(llvos_mpi_probe PRIVATE -Wall -Wextra)
add_test(NAME window_profile COMMAND "${Python3_EXECUTABLE}" -B
  "${CMAKE_SOURCE_DIR}/tests/window_profile.py" "${MPIEXEC_EXECUTABLE}"
  "${CMAKE_CURRENT_BINARY_DIR}/llvos.link" "$<TARGET_OBJECTS:llvos_mpi_probe>")
set_tests_properties(window_profile PROPERTIES TIMEOUT 120)
add_library(llvos_protocol_probe OBJECT ../protocol_probe.c)
target_link_libraries(llvos_protocol_probe PRIVATE MPI::MPI_C)
target_compile_options(llvos_protocol_probe PRIVATE -Wall -Wextra)
add_test(NAME protocol_profile COMMAND "${Python3_EXECUTABLE}" -B
  "${CMAKE_SOURCE_DIR}/tests/protocol_profile.py" "${MPIEXEC_EXECUTABLE}"
  "${CMAKE_CURRENT_BINARY_DIR}/llvos.link" "$<TARGET_OBJECTS:llvos_protocol_probe>")
set_tests_properties(protocol_profile PROPERTIES TIMEOUT 120)
add_library(llvos_lifetime_probe OBJECT ../lifetime_probe.c)
target_link_libraries(llvos_lifetime_probe PRIVATE MPI::MPI_C)
target_compile_options(llvos_lifetime_probe PRIVATE -Wall -Wextra)
add_test(NAME lifetime_profile COMMAND "${Python3_EXECUTABLE}" -B
  "${CMAKE_SOURCE_DIR}/tests/lifetime_profile.py" "${MPIEXEC_EXECUTABLE}"
  "${CMAKE_CURRENT_BINARY_DIR}/llvos.link" "$<TARGET_OBJECTS:llvos_lifetime_probe>")
set_tests_properties(lifetime_profile PROPERTIES TIMEOUT 120)
add_executable(llvos_progress ../progress.cpp)
target_compile_features(llvos_progress PRIVATE cxx_std_17)
target_compile_options(llvos_progress PRIVATE -Wall -Wextra)
target_include_directories(llvos_progress PRIVATE native)
target_link_libraries(llvos_progress PRIVATE llvos_runtime MPI::MPI_C)
add_test(NAME protocol_progress COMMAND "${MPIEXEC_EXECUTABLE}" ${MPIEXEC_NUMPROC_FLAG} 2
  ${MPIEXEC_PREFLAGS} "$<TARGET_FILE:llvos_progress>" ${MPIEXEC_POSTFLAGS})
set_tests_properties(protocol_progress PROPERTIES TIMEOUT 45)

foreach(suite diagnostics scaling)
  add_test(NAME model_${suite} COMMAND "${CMAKE_COMMAND}" -E env "PYTHONPATH=${CMAKE_SOURCE_DIR}/tests"
    "${Python3_EXECUTABLE}" -B "${CMAKE_CURRENT_SOURCE_DIR}/${suite}.py")
  set_tests_properties(model_${suite} PROPERTIES TIMEOUT 180)
endforeach()
