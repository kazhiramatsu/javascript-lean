import Test262AnnexEvalSyntax

/-!
Projected non-strict VariableEnvironments. A direct procedure eval has a private declarative frame. The two global routes use own mutable data properties. Existing bindings survive declaration, including a parameter or a non-configurable global. Publication preserves attributes. Unsupported global accessors or missing write targets are not successful executions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open GeneratorMeta (key unpack repack World)
open Objects (Object ObjectId)
open LexicalDynamic (declare put)

/-- Only mutable, initialized, non-aliased local cells occur in the grammar. -/
structure Local where
  main : Option V := none
  other : Option V := none

def Local.read (e : Local) : Name → Option V
  | .f => e.main
  | .alternate => e.other

def Local.set (e : Local) (x : Name) (v : V) :=
  match x with
  | .f => {e with main := some v}
  | .alternate => {e with other := some v}

structure State where
  globals : Object := {}
  locals : Local := {}
  functions : World := {helpers := .plain}
  returns : List (ObjectId × Literal) := []
  checked : Nat := 0

def own (g : Object) (x : String) : Option V := do
  let .data v _ _ _ ← g.own (key x) | none
  pure v

def get (s : State) (home : Home) (name : Name) :=
  match home with
  | .caller => s.locals.read name
  | .global => own s.globals name.spelling

def ensure (home : Home) (deletable : Bool) (x : Name) (s : State) : Option State :=
  match home with
  | .caller =>
    if (s.locals.read x).isSome then some s
    else some {s with locals := s.locals.set x .undef}
  | .global => do
    let g ← declare s.globals (key x.spelling) deletable
    pure {s with globals := g}

def overwrite (g : Object) (x : String) (v : V) : Option Object := do
  let .data _ true _ _ ← g.own (key x) | none
  put g (key x) v

def write (home : Home) (x : Name) (v : V) (s : State) : Option State :=
  match home with
  | .caller => do
    guard ((s.locals.read x).isSome)
    pure {s with locals := s.locals.set x v}
  | .global => do
    let g ← overwrite s.globals x.spelling v
    pure {s with globals := g}

theorem ensure_existing {s home x old} (had : get s home x = some old) (flag) :
    ensure home flag x s = some s := by
  cases home with
  | caller =>
    rw [ensure,show s.locals.read x = some old from had]
    rfl
  | global =>
    obtain ⟨d,found,_⟩ := unpack had
    exact repack (LexicalDynamic.declare_existing found flag) rfl

theorem ensure_absent_global {s : State} {x : Name}
    (missing : s.globals.own (key x.spelling) = none)
    (ext : s.globals.extensible = true) (flag) :
    ∃ t, ensure .global flag x s = some t ∧
      t.globals.own (key x.spelling) = some (.data .undef true true flag) ∧
      t.locals = s.locals := by
  obtain ⟨_,ok,d,_⟩ := LexicalDynamic.declare_new missing ext flag
  exact ⟨_,repack ok rfl,d,rfl⟩

theorem ensure_absent_local {s : State} {x : Name}
    (missing : s.locals.read x = none) (flag) :
    ∃ t, ensure .caller flag x s = some t ∧ get t .caller x = some .undef ∧
      t.globals = s.globals := by
  rw [ensure,missing]
  exact ⟨_,rfl,by cases x <;> rfl,rfl⟩

theorem overwrite_iff {g x v t} :
    overwrite g x v = some t ↔
      ∃ old e c, g.own (key x) = some (.data old true e c) ∧
        t = g.put (key x) (.data v true e c) := by
  constructor
  · intro ok
    obtain ⟨d,had,ok⟩ := unpack ok
    cases d with
    | accessor => cases ok
    | data old w e c =>
      cases w with
      | false => cases ok
      | true =>
        change put g (key x) v = some t at ok
        rw [put,had] at ok
        exact ⟨_,_,_,had,(Option.some.inj ok).symm⟩
  · rintro ⟨old,e,c,had,rfl⟩
    exact repack had (by change put _ _ _ = _; rw [put,had])

theorem global_written {s t : State} {x v} (ok : write .global x v s = some t) :
    get t .global x = some v ∧
    ∃ old e c, s.globals.own (key x.spelling) = some (.data old true e c) ∧
      t.globals.own (key x.spelling) = some (.data v true e c) ∧
      t.locals = s.locals := by
  obtain ⟨_,changeG,eq⟩ := unpack ok
  cases eq
  obtain ⟨old,e,c,had,rfl⟩ := overwrite_iff.mp changeG
  exact ⟨repack (Object.own_put ..) rfl,_,_,_,had,Object.own_put ..,rfl⟩

theorem local_written {s t : State} {x v} (ok : write .caller x v s = some t) :
    get t .caller x = some v ∧ t.globals = s.globals := by
  obtain ⟨⟨⟩,_,eq⟩ := unpack ok
  cases eq
  cases x <;> exact ⟨rfl,rfl⟩

end JsProof.Test262.AnnexEval
