import ObjectDateArgumentValue

/-!
ECMA-262 §21.4.2.1, one argument before allocation. Existing Date
slots bypass even an abrupt @@toPrimitive getter. Otherwise use the
default hint and the post-conversion heap on all continuations. The
user callbacks in this fragment do not write internal Date slots.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates.Argument
open Conversion

variable {S : Type} {ops : Operations S} {symbol : SymbolId}
  {w : World S} {h : Heap S} {v : Value}

def normalize : Epoch → Epoch
  | .invalid => .invalid
  | .finite n => Epoch.clip n

def fallback (ops : Operations S) (symbol : SymbolId) (h : Heap S) (v : Value) :=
  (Exotic.run ops symbol h none v).bind fun r =>
    Outcome.bind r fun x t => (primitive x).map (fun c => (c,t))

def run (ops : Operations S) (symbol : SymbolId) (w : World S) (v : Value) : Option (Outcome S Epoch) :=
  match w.slot v with
  | some (_,e) => some (.normal (normalize e),w.heap)
  | none => fallback ops symbol w.heap v

inductive Fallback (ops : Operations S) (symbol : SymbolId) (h : Heap S)
    (v : Value) : Outcome S Epoch → Prop where
  | bad : Exotic.Converts ops symbol h none v (.typeError,t) →
      Fallback ops symbol h v (.typeError,t)
  | raised : Exotic.Converts ops symbol h none v (.throwValue x,t) →
      Fallback ops symbol h v (.throwValue x,t)
  | value : Exotic.Converts ops symbol h none v (.normal x,t) →
      Interpreted x c → Fallback ops symbol h v (c,t)

inductive Steps (ops : Operations S) (symbol : SymbolId) (w : World S)
    (v : Value) : Outcome S Epoch → Prop where
  | bypass : w.slot v = some (i,e) → Steps ops symbol w v (.normal (normalize e),w.heap)
  | other : w.slot v = none → Fallback ops symbol w.heap v out → Steps ops symbol w v out

variable {t : Heap S} {out : Outcome S Epoch}

theorem fallback_iff : fallback ops symbol h v = some out ↔ Fallback ops symbol h v out := by
  constructor
  · intro ok
    unfold fallback at ok
    obtain ⟨⟨answer,t⟩,call,ok⟩ := Assign.bind_some_iff.mp ok
    have ran := Exotic.run_iff.mp call
    cases answer with
    | typeError => cases ok; exact .bad ran
    | throwValue => cases ok; exact .raised ran
    | normal x =>
      change (primitive x).map (fun c => (c,t)) = some out at ok
      cases interpreted : primitive x with
      | none => rw [interpreted] at ok; cases ok
      | some c => rw [interpreted] at ok; cases ok; exact .value ran (primitive_iff.mp interpreted)
  · intro done
    unfold fallback
    cases done with
    | bad h | raised h => rw [Exotic.run_iff.mpr h];rfl
    | @value x u c a b =>
      rw [Exotic.run_iff.mpr a]
      change (primitive x).map (fun v => (v,u)) = _
      rw [primitive_iff.mpr b];rfl

theorem run_iff : run ops symbol w v = some out ↔ Steps ops symbol w v out := by
  constructor
  · intro ok
    unfold run at ok
    cases slot : w.slot v with
    | none => rw [slot] at ok; exact .other slot (fallback_iff.mp ok)
    | some pair =>
      obtain ⟨i,e⟩ := pair
      rw [slot] at ok; cases ok; exact .bypass slot
  · intro steps
    cases steps with
    | bypass slot => rw [run,slot]
    | other slot f => rw [run,slot]; exact fallback_iff.mpr f

theorem unique {b} (x : Steps ops symbol w v out) (y : Steps ops symbol w v b) :
    out = b := Option.some.inj ((run_iff.mpr x).symm.trans (run_iff.mpr y))

theorem clipped {e} (x : Steps ops symbol w v (.normal e,t)) : e.Valid := by
  cases x with
  | @bypass _ original =>
    cases original with
    | invalid => trivial
    | finite n => exact Epoch.clipped n
  | other _ f => cases f with | value _ ok => exact valid ok

end JsProof.Objects.Dates.Argument
