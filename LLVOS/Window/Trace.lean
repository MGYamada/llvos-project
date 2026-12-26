module

public import LLVOS.Window.Projection
public import LLVOS.Trace

@[expose] public section

namespace LLVOS.Window.Native

export LLVOS.RankTrace (Event Trace compareTrace mismatch)

namespace Event
export LLVOS.RankTrace.Event (mk parse label fieldName difference)
end Event

def chunkWords := 65536

end LLVOS.Window.Native
