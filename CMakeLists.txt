cmake_minimum_required(VERSION 3.24)
project(LLVOS VERSION 0.1.4 LANGUAGES C CXX)

find_package(MPI REQUIRED COMPONENTS C)
if(NOT MPI_C_VERSION STREQUAL "5.0")
  message(FATAL_ERROR "LLVOS requires exactly MPI standard 5.0. Found ${MPI_C_VERSION} in ${MPI_C_COMPILER}")
endif()

find_program(LLVM_CONFIG NAMES llvm-config-23 llvm-config HINTS /opt/homebrew/opt/llvm/bin REQUIRED)
function(llvm_config out)
  execute_process(COMMAND "${LLVM_CONFIG}" ${ARGN} OUTPUT_VARIABLE value
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
  set(${out} "${value}" PARENT_SCOPE)
endfunction()
llvm_config(LLVM_VERSION --version)
if(NOT LLVM_VERSION STREQUAL "23.1.7")
  message(FATAL_ERROR "LLVOS currently targets LLVM 23.1.7. Found ${LLVM_VERSION}")
endif()
llvm_config(LLVM_INCLUDES --includedir)
llvm_config(LLVM_BINDIR --bindir)
foreach(tool llvm-as llvm-dis opt lli)
  if(NOT EXISTS "${LLVM_BINDIR}/${tool}")
    message(FATAL_ERROR "Missing ${LLVM_BINDIR}/${tool}. Set LLVM_CONFIG to a complete LLVM 23.1.7 toolchain")
  endif()
endforeach()
message(STATUS "LLVM tools: ${LLVM_BINDIR}")
# The CLI also works before CMake when llvm-config is on PATH. Keep the
# host toolchain separate from the MPI/Lean linker command.
set(host_cc "${CMAKE_C_COMPILER}")
if(APPLE)
  # The system driver selects the active SDK outside CMake as well.
  set(host_cc "/usr/bin/cc")
endif()
file(GENERATE OUTPUT "${CMAKE_BINARY_DIR}/llvos.llvm"
  CONTENT "${LLVM_BINDIR}\n${host_cc}\n${MPIEXEC_EXECUTABLE}\n${LLVM_CONFIG}\n")
option(LLVOS_STATIC_LLVM "Use LLVM component archives in the generated executable" OFF)
if(LLVOS_STATIC_LLVM)
  llvm_config(archives --link-static --libfiles orcjit native irreader passes linker)
  llvm_config(system_libs --link-static --system-libs orcjit native irreader passes linker)
  separate_arguments(llvm_libraries UNIX_COMMAND "${archives}")
  separate_arguments(system_libs UNIX_COMMAND "${system_libs}")
  # leanc has its own sysroot. Resolve LLVM's external dependencies on the
  # build host, keeping the standard C runtime flags for the Lean toolchain.
  foreach(lib IN LISTS system_libs)
    if(lib MATCHES "^-l(.+)$" AND NOT lib MATCHES "^-l(rt|dl|m|pthread)$")
      string(SUBSTRING "${lib}" 2 -1 name)
      unset(dependency)
      find_library(dependency NAMES "${name}" NO_CACHE REQUIRED)
      list(APPEND llvm_libraries "${dependency}")
    else()
      list(APPEND llvm_libraries "${lib}")
    endif()
  endforeach()
else()
  llvm_config(llvm_libraries --link-shared --libfiles orcjit native irreader passes)
  if(NOT EXISTS "${llvm_libraries}")
    message(FATAL_ERROR "Expected a shared LLVM library. Found '${llvm_libraries}'")
  endif()
endif()

find_program(LAKE lake REQUIRED)
find_program(LEAN lean REQUIRED)
execute_process(COMMAND "${LEAN}" --print-prefix WORKING_DIRECTORY "${CMAKE_SOURCE_DIR}"
  OUTPUT_VARIABLE LEAN_PREFIX OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
set(LEAN_BUILD "${CMAKE_SOURCE_DIR}/.lake/build/lib")
set(lean_archives "${LEAN_BUILD}/libllvos_LLVOS.a" "${LEAN_BUILD}/libllvos_FinSystem.a"
  "${LEAN_BUILD}/libllvos_CoTangent.a")
add_custom_target(llvos ALL
  COMMAND "${LAKE}" build llvos LLVOS:static FinSystem:static CoTangent:static
  BYPRODUCTS ${lean_archives}
  WORKING_DIRECTORY "${CMAKE_SOURCE_DIR}" VERBATIM)

add_library(llvos_runtime STATIC
  native/EmbeddedMain.cpp native/DefaultPolicy.c native/Launch.cpp native/Jit.cpp native/ObjectCache.cpp
  native/Runtime.cpp native/Control.cpp native/Memory.cpp native/Slice.cpp native/Mpi.cpp native/RankTrace.cpp)
target_compile_features(llvos_runtime PRIVATE cxx_std_17)
target_compile_options(llvos_runtime PRIVATE -Wall -Wextra)
# Invalidate generated code across local rebuilds as well as releases.
# The emitted IR itself is always included separately in each cache key.
set(generator_inputs "${PROJECT_VERSION}")
foreach(file Jit.cpp Runtime.hpp ObjectCache.cpp Policy.hpp)
  set(path "${CMAKE_SOURCE_DIR}/native/${file}")
  set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${path}")
  file(SHA256 "${path}" checksum)
  string(APPEND generator_inputs ":${checksum}")
endforeach()
string(SHA256 generator_id "${generator_inputs}")
target_compile_definitions(llvos_runtime PRIVATE LLVOS_GENERATOR_ID="${generator_id}")
target_include_directories(llvos_runtime SYSTEM PRIVATE "${LLVM_INCLUDES}" "${LEAN_PREFIX}/include")
target_link_libraries(llvos_runtime PRIVATE MPI::MPI_C)
set(native_libs ${llvm_libraries} ${MPI_C_LIBRARIES})

# Pass arguments directly to leanc. Keep absolute library paths so an
# unrelated library on the launcher's build host cannot win a -l lookup.
separate_arguments(mpi_link_flags UNIX_COMMAND "${MPI_C_LINK_FLAGS}")
set(flags "${LEAN_PREFIX}/bin/leanc" "$<TARGET_FILE:llvos_runtime>"
  ${lean_archives} "-linitialize_minimal" ${native_libs} ${mpi_link_flags})
if(CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_CXX_COMPILER_ID STREQUAL "GNU")
  # Use one glibc for the startup objects and the MPI dependencies. ORC's
  # ELF registration also needs the GCC unwinder for whole .eh_frame sections.
  function(gcc_file out file)
    execute_process(COMMAND "${CMAKE_CXX_COMPILER}" "-print-file-name=${file}"
      OUTPUT_VARIABLE path OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
    if(NOT IS_ABSOLUTE "${path}" OR NOT EXISTS "${path}")
      message(FATAL_ERROR "Cannot locate ${file} for leanc")
    endif()
    file(REAL_PATH "${path}" path)
    set(${out} "${path}" PARENT_SCOPE)
  endfunction()
  gcc_file(startup Scrt1.o)
  gcc_file(stdcxx libstdc++.so)
  gcc_file(unwinder libgcc_s.so.1)
  get_filename_component(crt_dir "${startup}" DIRECTORY)
  # Keep GCC's exception runtime first. Satisfy Lean's additional ABI
  # symbols dynamically so leanc cannot pull in a second static __cxa_throw.
  find_library(CXX_ABI NAMES libc++abi.so.1 REQUIRED)
  list(APPEND flags "-B${crt_dir}/" "-L${crt_dir}"
    "${stdcxx}" "${unwinder}" "${CXX_ABI}")
elseif(CMAKE_SYSTEM_NAME STREQUAL "Linux")
  list(APPEND flags "-lstdc++")
endif()
foreach(lib IN LISTS native_libs)
  if(NOT IS_ABSOLUTE "${lib}" OR lib MATCHES "[.]a$")
    continue()
  endif()
  get_filename_component(dir "${lib}" DIRECTORY)
  if(dir AND NOT dir IN_LIST CMAKE_C_IMPLICIT_LINK_DIRECTORIES)
    list(APPEND rpaths "-Wl,-rpath,${dir}")
  endif()
endforeach()
list(REMOVE_DUPLICATES rpaths)
list(APPEND flags ${rpaths})
list(JOIN flags "\n" link_file)
file(GENERATE OUTPUT "${CMAKE_BINARY_DIR}/llvos.link" CONTENT "${link_file}\n")
message(STATUS "LLVM ${LLVM_VERSION}, MPI ${MPI_C_VERSION}, CPU memory")

# Keep ordinary LLVM tools independent of MPI. Only distributed execution
# path enters the MPI launcher. Both use the same checked image reader.
set(tool_bin "${CMAKE_BINARY_DIR}/bin")
file(MAKE_DIRECTORY "${tool_bin}")
add_library(llvos_input OBJECT native/Bitcode.cpp native/ToolInput.cpp)
add_library(llvos_command OBJECT native/Command.cpp)
add_executable(llvos-driver native/Driver.cpp $<TARGET_OBJECTS:llvos_command>)
set_target_properties(llvos-driver PROPERTIES RUNTIME_OUTPUT_DIRECTORY "${tool_bin}")
add_library(llvos_tool OBJECT native/Tool.cpp native/Link.cpp)
add_library(llvos_run OBJECT native/Run.cpp)
foreach(target llvos_input llvos_command llvos-driver llvos_tool llvos_run)
  target_compile_features(${target} PRIVATE cxx_std_17)
  target_compile_options(${target} PRIVATE -Wall -Wextra)
  target_include_directories(${target} SYSTEM PRIVATE "${LLVM_INCLUDES}" "${LEAN_PREFIX}/include")
endforeach()
target_compile_definitions(llvos_command PRIVATE LLVOS_LLVM_BIN="${LLVM_BINDIR}")
target_compile_definitions(llvos_input PRIVATE LLVOS_LLVM_BIN="${LLVM_BINDIR}")
target_compile_definitions(llvos-driver PRIVATE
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
set(run_flags ${flags})
list(POP_FRONT run_flags)
set(llo1_header "${CMAKE_BINARY_DIR}/generated/LLO1ABI.h")
add_custom_command(OUTPUT "${llo1_header}"
  COMMAND "${CMAKE_COMMAND}" -E make_directory "${CMAKE_BINARY_DIR}/generated"
  COMMAND "${LAKE}" env lean --run scripts/EmitABI.lean "${llo1_header}"
  WORKING_DIRECTORY "${CMAKE_SOURCE_DIR}"
  DEPENDS llvos LLVOS/ABI.lean scripts/EmitABI.lean VERBATIM)
add_library(llo1_library OBJECT native/LLO1Library.cpp)
target_compile_features(llo1_library PRIVATE cxx_std_17)
target_compile_options(llo1_library PRIVATE -Wall -Wextra -fno-rtti)
target_include_directories(llo1_library SYSTEM PRIVATE "${LLVM_INCLUDES}")
add_executable(llvos-import native/LLO1Import.cpp $<TARGET_OBJECTS:llo1_library>)
target_compile_features(llvos-import PRIVATE cxx_std_17)
target_link_libraries(llvos-import PRIVATE ${llvm_libraries})
set_target_properties(llvos-import PROPERTIES RUNTIME_OUTPUT_DIRECTORY "${tool_bin}")
install(TARGETS llvos-import RUNTIME DESTINATION lib/llvos/bin COMPONENT Runtime)
add_library(llo1_cpu STATIC native/LLO1.cpp native/LLO1Arrays.cpp native/LLO1Runtime.cpp
  $<TARGET_OBJECTS:llo1_library>
  native/LLO1Trace.cpp native/ObjectCache.cpp "${llo1_header}")
foreach(file native/LLO1.cpp native/LLO1Runtime.hpp native/LLO1Runtime.cpp LLVOS/ABI.lean)
  set_property(DIRECTORY APPEND PROPERTY CMAKE_CONFIGURE_DEPENDS "${CMAKE_SOURCE_DIR}/${file}")
  file(SHA256 "${CMAKE_SOURCE_DIR}/${file}" checksum)
  string(APPEND generator_inputs ":${checksum}")
endforeach()
string(SHA256 llo1_generator_id "${generator_inputs}")
target_compile_definitions(llo1_cpu PRIVATE LLVOS_GENERATOR_ID="${llo1_generator_id}")
add_library(llo1_main OBJECT native/LLO1Main.c)
add_dependencies(llo1_main llo1_cpu)
target_include_directories(llo1_main PRIVATE "${CMAKE_BINARY_DIR}/generated")
target_compile_features(llo1_cpu PRIVATE cxx_std_17)
target_compile_options(llo1_cpu PRIVATE -Wall -Wextra)
target_include_directories(llo1_cpu PUBLIC "${CMAKE_BINARY_DIR}/generated" native/include)
target_include_directories(llo1_cpu SYSTEM PRIVATE "${LLVM_INCLUDES}" "${LEAN_PREFIX}/include")
target_link_libraries(llo1_cpu PRIVATE MPI::MPI_C)
set(llo1_flags ${run_flags})
list(REMOVE_ITEM llo1_flags "$<TARGET_FILE:llvos_runtime>")
set(llo1_link_flags "${leanc}" "$<TARGET_FILE:llo1_cpu>" ${llo1_flags})
list(JOIN llo1_link_flags "\n" llo1_link_file)
file(GENERATE OUTPUT "${CMAKE_BINARY_DIR}/llvos.llo1" CONTENT "${llo1_link_file}\n")
add_custom_command(OUTPUT "${tool_bin}/llvos-image"
  COMMAND "${leanc}" $<TARGET_OBJECTS:llo1_main> "$<TARGET_FILE:llo1_cpu>" ${llo1_flags} -o "${tool_bin}/llvos-image"
  DEPENDS llvos llo1_cpu llo1_main $<TARGET_OBJECTS:llo1_main> ${lean_archives}
  COMMAND_EXPAND_LISTS VERBATIM)
add_library(llo1_source OBJECT native/LLO1Source.cpp)
target_compile_features(llo1_source PRIVATE cxx_std_17)
target_compile_options(llo1_source PRIVATE -Wall -Wextra)
target_include_directories(llo1_source SYSTEM PRIVATE "${LLVM_INCLUDES}")
target_link_libraries(llo1_source PRIVATE MPI::MPI_C llo1_cpu)
add_custom_command(OUTPUT "${tool_bin}/llvos-source"
  COMMAND "${leanc}" $<TARGET_OBJECTS:llo1_source> "$<TARGET_FILE:llo1_cpu>" ${llo1_flags} -o "${tool_bin}/llvos-source"
  DEPENDS llvos llo1_cpu llo1_source $<TARGET_OBJECTS:llo1_source> ${lean_archives}
  COMMAND_EXPAND_LISTS VERBATIM)
add_custom_target(llvos_image ALL DEPENDS "${tool_bin}/llvos-image" "${tool_bin}/llvos-source" llvos-import)
install(PROGRAMS "${tool_bin}/llvos-image" DESTINATION bin COMPONENT Runtime)
add_custom_command(OUTPUT "${tool_bin}/llvos-run"
  COMMAND "${leanc}" $<TARGET_OBJECTS:llvos_run> $<TARGET_OBJECTS:llvos_input>
    ${run_flags} -o "${tool_bin}/llvos-run"
  DEPENDS llvos llvos_runtime llvos_run llvos_input $<TARGET_OBJECTS:llvos_run>
    $<TARGET_OBJECTS:llvos_input> ${lean_archives}
  COMMAND_EXPAND_LISTS VERBATIM)
add_custom_target(llvos_tools ALL DEPENDS llvos-driver "${tool_bin}/llvos-tool" "${tool_bin}/llvos-run")
set(lean_cli "${CMAKE_SOURCE_DIR}/.lake/build/bin/llvos")
add_custom_command(TARGET llvos_tools POST_BUILD
  COMMAND "${CMAKE_COMMAND}" -E create_symlink "${lean_cli}" "${tool_bin}/llvos-cli" VERBATIM)
foreach(tool llvos llvos-as llvos-dis llvos-opt llvos-lli llvos-link)
  add_custom_command(TARGET llvos_tools POST_BUILD
    COMMAND "${CMAKE_COMMAND}" -E create_symlink llvos-driver "${tool_bin}/${tool}" VERBATIM)
endforeach()

# Only an explicit PATH selection should shadow the system LLVM tools.
set(compat_bin "${CMAKE_BINARY_DIR}/compat/bin")
file(MAKE_DIRECTORY "${compat_bin}")
foreach(tool llvm-as llvm-dis opt lli)
  # Remove only the links made by older builds in this build tree.
  if(IS_SYMLINK "${tool_bin}/${tool}")
    file(READ_SYMLINK "${tool_bin}/${tool}" old_target)
    if(old_target STREQUAL "llvos-driver")
      file(REMOVE "${tool_bin}/${tool}")
    endif()
  endif()
  add_custom_command(TARGET llvos_tools POST_BUILD
    COMMAND "${CMAKE_COMMAND}" -E create_symlink ../../bin/llvos-driver "${compat_bin}/${tool}" VERBATIM)
endforeach()

# The build tree and the movable installation share a private layout.
# All LLVOS-owned paths are relative to that root. Keep external tools
# and libraries pinned to the exact dependencies selected at configure time.
set(llvos_home lib/llvos)
# Checking clients need only the C runtime. Run the exact SDK checker as a
# child so no Lean, LLVM or MPI symbols leak into the embedding application.
add_library(llvos_check STATIC native/CheckClient.c)
set_target_properties(llvos_check PROPERTIES POSITION_INDEPENDENT_CODE ON EXPORT_NAME Check)
target_include_directories(llvos_check PUBLIC
  $<BUILD_INTERFACE:${CMAKE_SOURCE_DIR}/native/include> $<INSTALL_INTERFACE:include>)
target_compile_options(llvos_check PRIVATE -Wall -Wextra)
install(TARGETS llvos_check EXPORT LLVOS ARCHIVE DESTINATION lib COMPONENT SDK)
install(EXPORT LLVOS NAMESPACE LLVOS:: FILE LLVOSConfig.cmake DESTINATION lib/cmake/LLVOS COMPONENT SDK)
install(DIRECTORY native/include/llvos DESTINATION include COMPONENT SDK)
configure_file(scripts/llvos-lsp.py "${tool_bin}/llvos-lsp" COPYONLY
  FILE_PERMISSIONS OWNER_READ OWNER_WRITE OWNER_EXECUTE GROUP_READ GROUP_EXECUTE WORLD_READ WORLD_EXECUTE)
install(PROGRAMS "${tool_bin}/llvos-lsp" DESTINATION bin COMPONENT SDK)

# A statically linked opt exports its own LLVM symbols. Never load a second
# LLVM copy with independent option registries into the same process.
add_library(LLVOSPass MODULE native/PassPlugin.cpp)
set_target_properties(LLVOSPass PROPERTIES PREFIX "" SUFFIX ".so")
target_compile_features(LLVOSPass PRIVATE cxx_std_17)
target_compile_options(LLVOSPass PRIVATE -Wall -Wextra -fno-rtti)
target_include_directories(LLVOSPass SYSTEM PRIVATE "${LLVM_INCLUDES}")
target_link_libraries(LLVOSPass PRIVATE llvos_check)
if(NOT LLVOS_STATIC_LLVM)
  target_link_libraries(LLVOSPass PRIVATE ${llvm_libraries})
elseif(APPLE)
  target_link_options(LLVOSPass PRIVATE "LINKER:-undefined,dynamic_lookup")
endif()
install(TARGETS LLVOSPass LIBRARY DESTINATION "${llvos_home}" COMPONENT SDK)

install(FILES LICENSE NOTICE DESTINATION share/licenses/llvos COMPONENT Runtime)
install(TARGETS llvos-driver RUNTIME DESTINATION "${llvos_home}/bin" COMPONENT Runtime)
install(PROGRAMS "${tool_bin}/llvos-tool" "${tool_bin}/llvos-run"
  DESTINATION "${llvos_home}/bin" COMPONENT Runtime)
install(PROGRAMS "${lean_cli}" DESTINATION "${llvos_home}/bin" RENAME llvos-cli COMPONENT Runtime)
install(FILES "${CMAKE_BINARY_DIR}/llvos.llvm" DESTINATION "${llvos_home}" COMPONENT Runtime)
install(FILES native/include/llvos/llo1.h "${llo1_header}" DESTINATION include/llvos COMPONENT SDK)
install(TARGETS llo1_cpu llvos_runtime ARCHIVE DESTINATION "${llvos_home}" COMPONENT SDK)
install(FILES ${lean_archives} DESTINATION "${llvos_home}" COMPONENT SDK)
install(FILES examples/hello.llo examples/profile.llo examples/parameters.llo examples/llo1-step.llo
  examples/llo1-reverse.llo examples/llo1-wait.llo examples/llo1-carry.llo examples/llo1-parts.llo
  examples/llo1-gather.llo examples/llo1-reduce.llo
  examples/device.llo examples/device-split.llo examples/device-llvm.llo DESTINATION share/llvos/examples COMPONENT SDK)

set(installed_flags "")
foreach(flag IN LISTS flags)
  if(flag STREQUAL "$<TARGET_FILE:llvos_runtime>")
    set(flag "@llvos/$<TARGET_FILE_NAME:llvos_runtime>")
  elseif(flag IN_LIST lean_archives)
    get_filename_component(archive "${flag}" NAME)
    set(flag "@llvos/${archive}")
  endif()
  list(APPEND installed_flags "${flag}")
endforeach()
list(JOIN installed_flags "\n" installed_link_file)
string(REPLACE "@llvos/$<TARGET_FILE_NAME:llvos_runtime>" "@llvos/$<TARGET_FILE_NAME:llo1_cpu>"
  installed_llo1_link_file "${installed_link_file}")
file(GENERATE OUTPUT "${CMAKE_BINARY_DIR}/install/llvos.llo1" CONTENT "${installed_llo1_link_file}\n")
install(FILES "${CMAKE_BINARY_DIR}/install/llvos.llo1" DESTINATION "${llvos_home}" COMPONENT SDK)
file(GENERATE OUTPUT "${CMAKE_BINARY_DIR}/install/llvos.link" CONTENT "${installed_link_file}\n")
install(FILES "${CMAKE_BINARY_DIR}/install/llvos.link" DESTINATION "${llvos_home}" COMPONENT SDK)

function(install_driver_link name directory target component)
  set(staging "${CMAKE_BINARY_DIR}/install/${directory}")
  file(MAKE_DIRECTORY "${staging}")
  file(CREATE_LINK "${target}" "${staging}/${name}" SYMBOLIC)
  install(PROGRAMS "${staging}/${name}" DESTINATION "${directory}" COMPONENT "${component}")
endfunction()
foreach(tool llvos llvos-lli)
  install_driver_link("${tool}" bin "../${llvos_home}/bin/llvos-driver" Runtime)
endforeach()
foreach(tool llvos-as llvos-dis llvos-opt llvos-link)
  install_driver_link("${tool}" bin "../${llvos_home}/bin/llvos-driver" SDK)
endforeach()
foreach(tool llvm-as llvm-dis opt lli)
  install_driver_link("${tool}" compat/bin "../../${llvos_home}/bin/llvos-driver" Compatibility)
endforeach()

include(CTest)
if(BUILD_TESTING)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  add_test(NAME lean COMMAND "${LAKE}" test WORKING_DIRECTORY "${CMAKE_SOURCE_DIR}")
  add_test(NAME llo1 COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/llo1.py" "${tool_bin}" "${LLVM_BINDIR}" "${MPIEXEC_EXECUTABLE}")
  set_tests_properties(llo1 PROPERTIES TIMEOUT 180)
  foreach(client api wire)
    add_library(llo1_${client}_client OBJECT tests/llo1_${client}.c)
    add_dependencies(llo1_${client}_client llo1_cpu)
    target_link_libraries(llo1_${client}_client PRIVATE MPI::MPI_C llo1_cpu)
    add_custom_command(OUTPUT "${tool_bin}/llo1-${client}-test"
      COMMAND "${leanc}" $<TARGET_OBJECTS:llo1_${client}_client> "$<TARGET_FILE:llo1_cpu>" ${llo1_flags}
        -o "${tool_bin}/llo1-${client}-test"
      DEPENDS llvos llo1_cpu llo1_${client}_client $<TARGET_OBJECTS:llo1_${client}_client> ${lean_archives}
      COMMAND_EXPAND_LISTS VERBATIM)
    add_custom_target(llo1_${client}_test ALL DEPENDS "${tool_bin}/llo1-${client}-test")
  endforeach()
  foreach(suite llo1_ownership llo1_numeric llo1_reduce llo1_distribution llo1_source)
    add_test(NAME ${suite} COMMAND "${Python3_EXECUTABLE}" -B
      "${CMAKE_SOURCE_DIR}/tests/${suite}.py" "${tool_bin}" "${LLVM_BINDIR}" "${MPIEXEC_EXECUTABLE}")
    set_tests_properties(${suite} PROPERTIES TIMEOUT 240)
  endforeach()
  add_test(NAME version COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/version.py" "${PROJECT_VERSION}" "${tool_bin}" "${LLVM_VERSION}")
  add_test(NAME installation COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/installation.py" "${CMAKE_COMMAND}" "${CMAKE_BINARY_DIR}"
    "${LLVM_BINDIR}" "${MPIEXEC_EXECUTABLE}")
  set_tests_properties(installation PROPERTIES TIMEOUT 240)
  add_test(NAME llvm_input COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/llvm_input.py" "${CMAKE_BINARY_DIR}/llvos.link"
    "${LLVM_BINDIR}" "${host_cc}")
  foreach(suite llvm_cli distributed_bitcode)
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
    "${CMAKE_BINARY_DIR}/llvos.link" "${LLVM_BINDIR}/llvm-as")
  set_tests_properties(llvm_worker PROPERTIES TIMEOUT 240)
  add_library(llvos_control_probe OBJECT tests/control_probe.c)
  target_link_libraries(llvos_control_probe PRIVATE MPI::MPI_C)
  target_compile_options(llvos_control_probe PRIVATE -Wall -Wextra)
  add_test(NAME control COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/control.py" "${MPIEXEC_EXECUTABLE}"
    "${CMAKE_BINARY_DIR}/llvos.link" "${LLVM_BINDIR}/llvm-as" "$<TARGET_OBJECTS:llvos_control_probe>")
  set_tests_properties(control PROPERTIES TIMEOUT 360)
  add_test(NAME native COMMAND "${Python3_EXECUTABLE}" "${CMAKE_SOURCE_DIR}/tests/native.py"
    --mpiexec "${MPIEXEC_EXECUTABLE}" --llvm-as "${LLVM_BINDIR}/llvm-as"
    --config "${CMAKE_BINARY_DIR}/llvos.link")
  set_tests_properties(native PROPERTIES TIMEOUT 600)
  add_test(NAME launch COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/launch.py" "${MPIEXEC_EXECUTABLE}" "${CMAKE_BINARY_DIR}/llvos.link")
  set_tests_properties(launch PROPERTIES TIMEOUT 180)
  foreach(suite IN ITEMS shards stdout field_add life shard_ops stencil slices)
    add_test(NAME ${suite} COMMAND "${Python3_EXECUTABLE}" -B
      "${CMAKE_SOURCE_DIR}/tests/${suite}.py" "${MPIEXEC_EXECUTABLE}" "${CMAKE_BINARY_DIR}/llvos.link")
    set_tests_properties(${suite} PROPERTIES TIMEOUT 240)
  endforeach()
  add_test(NAME floating COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/floating.py" "${MPIEXEC_EXECUTABLE}" "${CMAKE_BINARY_DIR}/llvos.link"
    "${LLVM_BINDIR}/llvm-as")
  set_tests_properties(floating PROPERTIES TIMEOUT 300)
  add_test(NAME grid COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/grid.py" "${MPIEXEC_EXECUTABLE}" "${CMAKE_BINARY_DIR}/llvos.link")
  set_tests_properties(grid PROPERTIES TIMEOUT 240)
  # Each PMPI probe is linked only into its own test executable.
  add_library(llvos_mpi_probe OBJECT tests/mpi_probe.c)
  target_link_libraries(llvos_mpi_probe PRIVATE MPI::MPI_C)
  target_compile_options(llvos_mpi_probe PRIVATE -Wall -Wextra)
  add_test(NAME window_profile COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/window_profile.py" "${MPIEXEC_EXECUTABLE}"
    "${CMAKE_BINARY_DIR}/llvos.link" "$<TARGET_OBJECTS:llvos_mpi_probe>")
  set_tests_properties(window_profile PROPERTIES TIMEOUT 120)
  add_library(llvos_protocol_probe OBJECT tests/protocol_probe.c)
  target_link_libraries(llvos_protocol_probe PRIVATE MPI::MPI_C)
  target_compile_options(llvos_protocol_probe PRIVATE -Wall -Wextra)
  add_test(NAME protocol_profile COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/protocol_profile.py" "${MPIEXEC_EXECUTABLE}"
    "${CMAKE_BINARY_DIR}/llvos.link" "$<TARGET_OBJECTS:llvos_protocol_probe>")
  set_tests_properties(protocol_profile PROPERTIES TIMEOUT 120)
  add_library(llvos_lifetime_probe OBJECT tests/lifetime_probe.c)
  target_link_libraries(llvos_lifetime_probe PRIVATE MPI::MPI_C)
  target_compile_options(llvos_lifetime_probe PRIVATE -Wall -Wextra)
  add_test(NAME lifetime_profile COMMAND "${Python3_EXECUTABLE}" -B
    "${CMAKE_SOURCE_DIR}/tests/lifetime_profile.py" "${MPIEXEC_EXECUTABLE}"
    "${CMAKE_BINARY_DIR}/llvos.link" "$<TARGET_OBJECTS:llvos_lifetime_probe>")
  set_tests_properties(lifetime_profile PROPERTIES TIMEOUT 120)
  add_executable(llvos_progress tests/progress.cpp)
  target_compile_features(llvos_progress PRIVATE cxx_std_17)
  target_compile_options(llvos_progress PRIVATE -Wall -Wextra)
  target_include_directories(llvos_progress PRIVATE native)
  target_link_libraries(llvos_progress PRIVATE llvos_runtime MPI::MPI_C)
  add_test(NAME protocol_progress COMMAND "${MPIEXEC_EXECUTABLE}" ${MPIEXEC_NUMPROC_FLAG} 2
    ${MPIEXEC_PREFLAGS} "$<TARGET_FILE:llvos_progress>" ${MPIEXEC_POSTFLAGS})
  set_tests_properties(protocol_progress PROPERTIES TIMEOUT 45)
endif()
