import Test262StringCreationRealm

/-! Argument evaluation precedes the call or allocation. Entering
a closed immediate function allocates the closure in the projected
frame. The supported bodies end normally or return an array literal.
No strings are compiled by an empty direct eval call. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000

namespace JsProof.Test262.StringCreation
open Objects
open Objects.Strings
open StringScripts (World State getter proto lookup codec)
open Values (Text Datum Number)

def numeric (l : RoundMV.Literal) : Option Datum :=
  (RoundMV.evaluate l).map Datum.number

theorem numeric_iff : numeric l = some d ↔ ∃ x, RoundMV.Stable l x ∧ d = .number x := by
  constructor
  · intro ok
    obtain ⟨x,hit,rfl⟩ := Assign.map_some ok
    exact ⟨x,RoundMV.evaluate_iff.mp hit,rfl⟩
  · rintro ⟨x,stable,rfl⟩
    rw [numeric,RoundMV.evaluate_iff.mpr stable];rfl

inductive Argument where
  | missing
  | value (v : Datum)
  | symbol (description : Option Text)
  | emptyObject
  | array (xs : List Datum)
  | immediate (body : Option (List Datum))
  | emptyEval
  deriving Lean.ToExpr

def immediate (h : World) (body : Option (List Datum)) : Option (Objects.Value × World) := do
  let (_,t) := h.allocate (proto 34)
  match body with
  | none => return (.undef,t)
  | some ds =>
    let o ← Arrays.literal (some 1) (ds.map (fun d => some (.primitive d)))
    return StringScripts.fresh t o

def present (pair : Objects.Value × World) := (Creation.Input.supplied pair.1 none,pair.2)

def argument (h : World) : Argument → Option (Creation.Input × World)
  | .missing => some (.missing,h)
  | .value d => some (.supplied (.primitive d) none,h)
  | .symbol d => do
    let (s,t) ← StringScripts.atom (.symbol (d.map Datum.text)) h
    return (.supplied s d,t)
  | .emptyObject => some (present (StringScripts.fresh h (proto 0)))
  | .array xs => (StringCalls.array xs h).map present
  | .immediate body => (immediate h body).map present
  | .emptyEval => some (.supplied .undef none,h)

theorem empty_eval (h : World) :
    argument h .emptyEval = argument h (.value .undef) := rfl

theorem symbol_argument (h : World) (d : Option Text) :
    argument h (.symbol d) =
      some (.supplied (.symbol (13+h.extra.issued)) d,{h with extra.issued := h.extra.issued+1}) := by
  cases d <;> rfl

theorem array_argument (ok : argument h (.array xs) = some result) :
    ∃ o, Arrays.Constructs (some 1) (xs.map Objects.Value.primitive) (some o) ∧
      result = present (StringScripts.fresh h o) := by
  obtain ⟨pair,ran,rfl⟩ := Assign.map_some ok
  obtain ⟨o,created,rfl⟩ := StringCalls.constructed ran
  exact ⟨o,created,rfl⟩

structure Invocation where
  construct : Bool
  input : Argument
  deriving Lean.ToExpr

def invoke (h : World) (call : Invocation) := do
  let (.normal (.object i),t) ← StringScripts.lookup h 36 (PrimitiveHome.key "String") | none
  if i = 35 then
    let (a,u) ← argument t call.input
    Creation.run realm u call.construct a
  else none

def Invoked (h : World) (call : Invocation) (out : Outcome State Objects.Value) :=
  ∃ t a u,
    Get getter h 36 (PrimitiveHome.key "String") (.object 36) 3 (.normal (.object 35),t) ∧
    argument t call.input = some (a,u) ∧ Creation.Executed realm u call.construct a out

theorem invoke_iff : invoke h call = some out ↔ Invoked h call out := by
  constructor
  · intro ok
    obtain ⟨⟨c,t⟩,got,rest⟩ := Assign.bind_some_iff.mp ok
    cases c with
    | typeError | throwValue => cases rest
    | normal x =>
      cases x with
      | primitive | symbol => cases rest
      | object i =>
        dsimp only at rest
        split at rest
        next yes =>
          subst i
          obtain ⟨⟨a,u⟩,hit,ran⟩ := Assign.bind_some_iff.mp rest
          exact ⟨t,a,u,get_iff.mpr got,hit,Creation.run_iff.mp ran⟩
        next => cases rest
  · rintro ⟨t,a,u,got,hit,ran⟩
    have read := StringScripts.lookup_iff.mpr got
    rw [invoke,read]
    change (argument t call.input).bind (fun p => Creation.run realm p.2 call.construct p.1) = _
    rw [hit]
    exact Creation.run_iff.mpr ran

theorem symbol_type_error (d : Option Text) :
    Invoked initial ⟨true,.symbol d⟩
      (.typeError,{initial with extra.issued := initial.extra.issued+1}) :=
  ⟨initial,_,_,linkage.1,symbol_argument initial d,Creation.executed
    (Creation.no_symbol_box _ _ _ _)⟩

end JsProof.Test262.StringCreation
