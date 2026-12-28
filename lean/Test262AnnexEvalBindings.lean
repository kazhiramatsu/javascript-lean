import Test262AnnexEvalPublication

/-!
Declaration instantiation precedes execution. In this fragment replacing any block declaration by var causes no early errors and the intervening environments have no conflicting lexical declaration. Existing explicit names are skipped during the Annex B binding pass. Repeated block names preserve any present binding. An explicit eval function is admitted only at a fresh name.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AnnexEval
open GeneratorMeta (unpack repack)

/-- A top-level declaration of f is distinct from a legacy block copy.
The last top-level function, when present, wins over every var. -/
inductive Ordinary where
  | absent | variableName | function (result : Literal)

def ordinary : Code → Ordinary
  | [] => .absent
  | cmd::cs =>
    match ordinary cs with
    | .function b => .function b
    | rest =>
      match cmd with
      | .declare result => .function result
      | .variableF _ => .variableName
      | _ => rest

def legacy : Code → List Name
  | [] => []
  | .block b::cs => b.form.declarations ++ legacy cs
  | _::cs => legacy cs

def need (decl : Ordinary) : Name → Bool
  | .alternate => true
  | .f => match decl with
    | .absent => true
    | _ => false

def bindings (decl : Ordinary) (home : Home) (flag : Bool) : List Name → State → Option State
  | [],s => some s
  | x::xs,s =>
    (if need decl x then ensure home flag x s else some s) >>= bindings decl home flag xs

inductive Aliases (decl : Ordinary) (home : Home) (flag : Bool) :
    List Name → State → State → Prop where
  | nil : Aliases decl home flag [] s s
  | skip : need decl x = false → Aliases decl home flag xs s t →
      Aliases decl home flag (x::xs) s t
  | accept : need decl x = true → ensure home flag x s = some u →
      Aliases decl home flag xs u t → Aliases decl home flag (x::xs) s t

theorem bindings_iff {decl home flag xs s t} :
    bindings decl home flag xs s = some t ↔ Aliases decl home flag xs s t := by
  induction xs generalizing s with
  | nil =>
    constructor
    · intro ok; cases ok;exact .nil
    · intro ok; cases ok;rfl
  | cons x xs ih =>
    constructor
    · intro ok
      rw [bindings] at ok
      obtain ⟨_,h,tail⟩ := unpack ok
      cases p : need decl x with
      | false =>
        rw [p] at h
        cases h
        exact .skip p (ih.mp tail)
      | true =>
        rw [p] at h
        exact .accept p h (ih.mp tail)
    · intro ok
      cases ok with
      | skip h tail =>
        rw [bindings,h]
        exact repack rfl (ih.mpr tail)
      | accept h made tail =>
        rw [bindings,h]
        exact repack made (ih.mpr tail)

def explicitBinding (home : Home) (flag : Bool) (s : State) : Ordinary → Option State
  | .absent => some s
  | .variableName => ensure home flag .f s
  | .function b => do
    guard ((get s home .f).isNone)
    let u ← ensure home flag .f s
    publish home b u

def instantiate (home : Home) (flag : Bool) (code : Code) (s : State) : Option State := do
  let decl := ordinary code
  let u ← bindings decl home flag (legacy code) s
  explicitBinding home flag u decl

def Instantiated (home : Home) (flag : Bool) (cs : Code) (s t : State) : Prop :=
  ∃ u, Aliases (ordinary cs) home flag (legacy cs) s u ∧
    explicitBinding home flag u (ordinary cs) = some t

theorem instantiate_iff {home flag cs s t} :
    instantiate home flag cs s = some t ↔ Instantiated home flag cs s t := by
  constructor
  · intro ok
    obtain ⟨_,first,last⟩ := unpack ok
    exact ⟨_,bindings_iff.mp first,last⟩
  · rintro ⟨_,first,last⟩
    exact repack (bindings_iff.mpr first) last

theorem functions_precede (home flag s result) :
    explicitBinding home flag s (.function result) = some t ↔
    get s home .f = none ∧ ∃ u, ensure home flag .f s = some u ∧
      Installed home result u t := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,g,ok⟩ := unpack ok
    obtain ⟨_,a,b⟩ := unpack ok
    have empty : (get s home .f).isNone = true := ScopeEval.allowed g
    exact ⟨Option.isNone_iff_eq_none.mp empty,_,a,publish_iff.mp b⟩
  · rintro ⟨missing,_,a,b⟩
    rw [explicitBinding,missing]
    exact repack (x := ()) rfl (repack a (publish_iff.mpr b))

end JsProof.Test262.AnnexEval
