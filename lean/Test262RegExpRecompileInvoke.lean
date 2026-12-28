import Test262RegExpRecompileProbe

/-! Check the expected error constructor before the assertion thunk.
An uncaught call must return its own receiver. The following statement
starts with the precise heap and slots at completion, even on throws. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpRecompile
open Objects
open Values (Text)
open RegExpSetSite (Literal)
open Objects.RegExpRecompile (Exit Compiled compiled_iff)

inductive Expect where
  | normal | typeError | syntaxError
  deriving Lean.ToExpr

def Expect.exit (i : ObjectId) : Expect → Exit
  | .normal => .returned i
  | .typeError => .typeError
  | .syntaxError => .syntaxError

def Expect.path : Expect → List RegExpMatch.Lookup
  | .normal => []
  | .typeError => [label "TypeError" RegExpSource.typeError]
  | .syntaxError => [label "SyntaxError" syntaxId]

inductive Pattern where
  | text (s : Text)
  | absent
  | literal (x : Literal)
  | self
  deriving Lean.ToExpr

def argument (m : Machine) (name : String) (i : ObjectId) :
    Pattern → Option (Objects.Value × Machine)
  | .text s => some (.primitive (.text s),m)
  | .absent => some (.undef,m)
  | .literal x => do
    let (j,t) ← allocate m false x
    return (.object j,t)
  | .self => if (RegExpBirth.lookup name i).check m.heap then some (.object i,m) else none

inductive Argument (m : Machine) (name : String) (i : ObjectId) :
    Pattern → Objects.Value → Machine → Prop where
  | text : Argument m name i (.text s) (.primitive (.text s)) m
  | absent : Argument m name i .absent .undef m
  | literal : Allocated m false x j t → Argument m name i (.literal x) (.object j) t
  | self : (RegExpBirth.lookup name i).Read m.heap →
      Argument m name i .self (.object i) m

theorem evaluated (ok : argument m name i p = some (v,t)) : Argument m name i p v t := by
  cases p with
  | text => cases ok;exact .text
  | absent => cases ok;exact .absent
  | literal =>
    obtain ⟨⟨j,a⟩,created,done⟩ := Assign.bind_some_iff.mp ok
    cases done
    exact .literal (allocated created)
  | self =>
    rw [argument] at ok
    split at ok
    next hit => cases ok;exact .self (RegExpMatch.Lookup.read hit)
    next => cases ok

def optional : Option Text → Objects.Value
  | none => .undef
  | some f => .primitive (.text f)

def call (m : Machine) (i : ObjectId) (p f : Objects.Value) (goal : Expect) :
    Option Machine := do
  let (answer,u) ← Objects.RegExpRecompile.compile runtime m (.object i) p f
  if answer = goal.exit i then some u else none

theorem called (ok : call m i p f goal = some t) :
    Compiled runtime m (.object i) p f (goal.exit i,t) := by
  obtain ⟨⟨answer,u⟩,ran,done⟩ := Assign.bind_some_iff.mp ok
  dsimp only at done
  split at done
  next eq => cases done;rw [eq] at ran;exact compiled_iff.mp ran
  next => cases done

def invoke (m : Machine) (name : String) (i : ObjectId) (p : Pattern)
    (f : Option Text) (goal : Expect) : Option Machine := do
  if RegExpMatch.resolve m.heap goal.path && (RegExpBirth.lookup name i).check m.heap &&
      (method i).check m.heap then
    let (v,t) ← argument m name i p
    call t i v (optional f) goal
  else none

structure Invoked (m : Machine) (name : String) (i : ObjectId) (p : Pattern)
    (f : Option Text) (goal : Expect) (t : Machine) : Prop where
  error : RegExpMatch.Resolved m.heap goal.path
  receiver : (RegExpBirth.lookup name i).Read m.heap
  lookup : (method i).Read m.heap
  body : ∃ v u, Argument m name i p v u ∧
    Compiled runtime u (.object i) v (optional f) (goal.exit i,t)

theorem invoked (ok : invoke m name i p f goal = some t) : Invoked m name i p f goal t := by
  unfold invoke at ok
  split at ok
  next good =>
    obtain ⟨both,method⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨error,receiver⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨⟨v,u⟩,arg,ran⟩ := Assign.bind_some_iff.mp ok
    exact ⟨RegExpMatch.resolved error,RegExpMatch.Lookup.read receiver,RegExpMatch.Lookup.read method,
      v,u,evaluated arg,called ran⟩
  next => cases ok

end JsProof.Test262.RegExpRecompile
