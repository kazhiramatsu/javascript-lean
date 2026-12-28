import Test262TryScopeCells
import Test262ForOfScopeProbe
import Test262ScopeEvalInstantiation

/-!
An ordinary catch parameter is initialized before the block. In the exact-length dense-array forms the omitted element selects a default, after the first element if present. The probe created in that default captures the parameter environment. The optional direct eval is separately gated to the non-strict profile.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TryScope
open ParameterScope (Store Chain Region Closure Cell globals parameters variables Resolves)
open JsProof.Values (Datum Text)
open GeneratorMeta (unpack repack)

inductive Payload where
  | scalar (x : Datum)
  | items (xs : List Datum)
  | undef
  deriving Lean.ToExpr

inductive Pattern where
  | other
  | simple
  | defaults (first : Bool) (source : Option Text)
  deriving Lean.ToExpr

def Pattern.code : Pattern → Option Text
  | .defaults _ source => source
  | _ => none

def Pattern.hasX : Pattern → Bool
  | .other => false
  | .simple => true
  | .defaults first _ => first

def evalWrite (source : Text) (s : Store) : Option Store := do
  let plan ← ScopeEval.perform false [["_"]] source
  guard (plan.declaration.name = "x")
  let .caller := plan.place | none
  let some v := plan.declaration.initial | none
  s.assign "x" parameters (.value v)

theorem eval_evidence {source s t} (ok : evalWrite source s = some t)
    (missing : s.slot .parameter "x" = none) :
    ∃ v, ScopeEval.Performed false [["_"]] source ⟨⟨"x",some v⟩,.caller⟩ ∧
      t = s.put .global "x" (some (.value v)) := by
  obtain ⟨⟨⟨name,init⟩,place⟩,parsed,ok⟩ := unpack ok
  obtain ⟨_,guarded,ok⟩ := unpack ok
  unfold guard at guarded
  split at guarded
  · rename_i h
    change name = "x" at h
    cases h
    cases place with
    | caller =>
      cases init with
      | some v =>
        obtain ⟨r,_,path,hit,eq⟩ := ParameterScope.assigned (show
          s.assign "x" parameters (.value v) = some t from ok)
        refine ⟨v,ScopeEval.performed parsed,?_⟩
        cases path with
        | here bound => rw [missing] at bound;cases bound
        | parent _ rest =>
          cases rest with
          | here => exact eq
          | parent _ impossible => cases impossible
      | none => cases ok
    | _ => cases ok
  · cases guarded

def asArray (xs : List Datum) := xs.map Objects.Value.primitive

def enter (s : Store) (p : Pattern) (payload : Payload) : Option Store := do
  let s := if p.hasX then s.put .parameter "x" none else s
  match p,payload with
  | .other,.scalar x => pure (s.put .parameter "_" (some (.value x)))
  | .simple,.scalar x => Effect.update parameters s (.initX x)
  | .defaults first source,.items items =>
    let n := if first then 1 else 0
    guard (items.length = n)
    let s := s.put .parameter "_" none
    let s ← if first then do
      let .primitive x := ForOf.Lexical.atValue (asArray items) 0 | none
      Effect.update parameters s (.initX x)
    else pure s
    guard (ForOf.Lexical.atValue (asArray items) n = .undef)
    let s ← match source with
      | none => some s
      | some code => do
        guard (!first)
        evalWrite code s
    let t ← save "probeParam" parameters s
    pure (t.put .parameter "_" (some (.function ⟨parameters,"x"⟩)))
  | _,_ => none

theorem empty_default :
    ForOf.Lexical.atValue (asArray []) 0 = .undef := rfl

theorem first_default (x : Datum) :
    ForOf.Lexical.atValue (asArray [x]) 0 = .primitive x ∧
    ForOf.Lexical.atValue (asArray [x]) 1 = .undef := ⟨rfl,rfl⟩

theorem parameter_retained (s : Store) (x later : Datum) :
    ((Closure.mk parameters "x").invoke
      ((s.put .parameter "x" (some (.value x))).put .global "x" (some (.value later)))) =
      some x := by
  have localSlot := Store.put_here s .parameter "x" (some (.value x))
  have keep := Store.put_elsewhere (s.put .parameter "x" (some (.value x)))
    (by decide : Region.parameter ≠ Region.global) "x" "x" (some (.value later))
  have bound := keep.trans localSlot
  exact ParameterScope.invoked_iff.mpr ⟨_,.here bound,bound⟩

theorem lexical_tdz (s : Store) :
    (Closure.mk variables "x").invoke (s.put .variable "x" none) = none := by
  rw [Closure.invoke]
  dsimp only [variables]
  rw [ParameterScope.tdz (Store.put_here s .variable "x" none) parameters]
  rfl

theorem block_open (s : Store) (x outer : Datum) (unbound : s.slot .parameter "x" = none) :
    let t := (s.put .variable "x" (some (.value x))).put .global "x" (some (.value outer))
    (Closure.mk parameters "x").invoke t = some outer ∧
    (Closure.mk variables "x").invoke t = some x :=
  ParameterScope.separated s "x" x outer unbound

end JsProof.Test262.TryScope
