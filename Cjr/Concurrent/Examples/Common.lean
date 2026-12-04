import Cjr.Concurrent.Properties
import Cjr.Exceptions.Examples

namespace Cjr.Concurrent.Examples

def getVar (x : String) : Expr := .get (.var x)
def bindFuture (x : String) (child continuation : Expr) : Expr := .letE (some x) (.spawn child) continuation

end Cjr.Concurrent.Examples
