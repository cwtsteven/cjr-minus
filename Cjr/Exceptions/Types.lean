import Cjr.Syntax

namespace Cjr.Exceptions

def illegalSynchronization := "IllegalSynchronizationStateException"

def knownType (ds : List ExceptionDecl) (name : String) : Bool :=
  name == "Exception" || name == illegalSynchronization || ds.any (fun d => d.name == name)

def subtypeFuel (ds : List ExceptionDecl) : Nat → String → String → Bool
  | 0, _, _ => false
  | n+1, child, parent =>
    if child == parent then knownType ds child
    else if child == illegalSynchronization then parent == "Exception"
    else if child == "Exception" then false
    else match ds.find? (fun d => d.name == child) with
      | none => false
      | some d => subtypeFuel ds n d.parent parent

def subtype (ds : List ExceptionDecl) (child parent : String) : Bool :=
  subtypeFuel ds (ds.length + 1) child parent

/-- Finite, distinct, rooted declarations; fuel detects cycles without partial recursion. -/
def validDeclarations (ds : List ExceptionDecl) : Bool :=
  (ds.map (·.name)).eraseDups.length == ds.length && ds.all (fun d =>
    !d.name.isEmpty && d.name != "Exception" && d.name != "Error" && d.name != illegalSynchronization &&
    d.parent != illegalSynchronization && knownType ds d.parent && subtype ds d.name "Exception")

def matchesType (ds : List ExceptionDecl) (typeName : String) (types : List String) : Bool :=
  if types.isEmpty then subtype ds typeName "Exception"
  else types.any (subtype ds typeName)

def validCatchTypes (ds : List ExceptionDecl) (hs : List Catch) : Bool :=
  hs.all (fun (.handler types _ _) => types.all (knownType ds))

/-- The first matching clause wins; the same reference is substituted into its binding. -/
def select (ds : List ExceptionDecl) (typeName : String) (id : ExceptionId) : List Catch → Option Expr
  | [] => none
  | .handler types binder body :: hs =>
    if matchesType ds typeName types then some (substBinder binder (.lit (.exception id)) body)
    else select ds typeName id hs

@[simp] theorem select_first {id : ExceptionId} (h : matchesType ds name types = true) :
    select ds name id (.handler types binder body :: rest) =
      some (substBinder binder (.lit (.exception id)) body) := by simp [select, h]

@[simp] theorem select_skip {id : ExceptionId} (h : matchesType ds name types = false) :
    select ds name id (.handler types binder body :: rest) = select ds name id rest := by
  simp [select, h]

end Cjr.Exceptions
