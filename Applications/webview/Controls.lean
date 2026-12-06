import Webview

open Cjr Cjr.Webview

namespace Controls

private def int (n : Int) : Expr := .val (.lit (.int n))
private def bool (b : Bool) : Expr := .val (.lit (.bool b))
private def seqs : List Expr → Expr
  | [] => .val (.lit .unit)
  | [last] => last
  | first :: rest => .seq first (seqs rest)

def program : Cangjie.Prog := Id.run do
  let view := Expr.var "view"
  let event := Expr.var "event"
  let status := int 1
  let reset := int 2
  let level := int 3
  let resetLevel := seqs [setValue view level (int 50), setText view status (text "Reset"),
    setEnabled view reset (bool false)]
  let changedLevel := seqs [setText view status (text "Level changed"), setEnabled view reset (bool true)]
  let handle := Expr.ifE (.binOp .eq (eventKind event) closed) (.assign "running" (bool false))
    (.ifE (.binOp .eq (eventId event) reset) resetLevel changedLevel)
  let worker := Expr.spawn (.varBind "running" (bool true)
    (.whileE (.var "running") (.letE (some "event") (nextEvent view) handle)))
  let body := seqs [label view status (text "Opening"), button view reset (text "Reset level"),
    slider view level (text "Level") (int 0) (int 100) (int 50), setEnabled view reset (bool false),
    .letE (some "worker") worker (seqs [setText view status (text "Ready"), .get (.var "worker")])]
  return { main := .letE (some "view") openView (.tryE body [] (some (closeView view))) }

end Controls

def main (args : List String) : IO Unit := do
  let [output] := args | throw (IO.userError "Expected an output .cj path")
  match Cjr.Cangjie.emit Controls.program with
  | .ok source => IO.FS.writeFile output source
  | .error errors => throw (IO.userError (String.intercalate "\n" errors))
