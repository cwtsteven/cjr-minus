import Cjr.Cangjie.Emit

/-! CJR− calls to the Cangjie browser host in this directory. Host calls are free
names resolved by the native compiler. They introduce no new core reduction rules. -/
namespace Cjr.Webview

@[simp] private def call (name : String) (args : List Expr) : Expr :=
  .app (.var name) (.struct [] args)

@[simp] private def integer (n : Int) : Expr := .val (.lit (.int n))

def openView : Expr := call "uiOpen" []
def closeView (view : Expr) : Expr := call "uiClose" [view]

/-- Copy UTF-8 from a caller-owned CJR allocation, one byte per integer cell. -/
def fromUtf8 (cells count : Expr) : Expr := call "uiUtf8" [cells, count]

/-- A static caption. The private buffer is local to this expression. -/
def text (caption : String) : Expr := Id.run do
  let bytes := caption.toUTF8.data.toList
  let p := Expr.var "captionBytes"
  let writes := bytes.zipIdx.map fun (byte, i) =>
    Expr.store (.offset p (integer i)) (integer byte.toNat)
  let copy := writes.foldr Expr.seq (fromUtf8 p (integer bytes.length))
  return .letE (some "captionBytes") (.alloc (integer (max bytes.length 1)))
    (.tryE copy [] (some (.free p)))

def label (view id caption : Expr) : Expr := call "uiLabel" [view, id, caption]
def button (view id caption : Expr) : Expr := call "uiButton" [view, id, caption]
def slider (view id caption low high value : Expr) : Expr :=
  call "uiSlider" [view, id, caption, low, high, value]

def setText (view id caption : Expr) : Expr := call "uiSetText" [view, id, caption]
def setEnabled (view id enabled : Expr) : Expr := call "uiSetEnabled" [view, id, enabled]
def setValue (view id value : Expr) : Expr := call "uiSetValue" [view, id, value]

def nextEvent (view : Expr) : Expr := call "uiNextEvent" [view]
def eventKind (e : Expr) : Expr := .structLoad e 0
def eventId (e : Expr) : Expr := .structLoad e 1
def eventValue (e : Expr) : Expr := .structLoad e 2
def closed : Expr := integer 0
def clicked : Expr := integer 1
def changed : Expr := integer 2

end Cjr.Webview
