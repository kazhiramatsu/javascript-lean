import Test262TemporalTypesForms

/-!
Evaluate argument expressions before entering the builtin. The
intermediate world after those expressions is retained separately
from the world after conversion. In particular Duration.compare
allocates both object literals before converting either one.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

open TemporalInvalid (New BeforeString Denied)
open TemporalConstruct (Input)

inductive Operands (r : Realm) (s : Site) (w : World S) :
    Form → List V → World S → Stage → World S → Prop where
  | bare : single s.op = true → Operands r s w .none [] w .proceed w
  | diff {x : Input} {i u t} : difference s.op = true → x.family = s.family →
      New r w x i u → Ready r u s.family i → BeforeString r u i false t →
      Operands r s w (.instanceArg x) [.object i] u .proceed t
  | fromSlot {x : Input} {i u} : s.op = .fromString → fromBranded s.family x.family = true →
      New r w x i u → Ready r u x.family i →
      Operands r s w (.instanceArg x) [.object i] u .proceed u
  | utc : s.op = .toZonedDateTime → s.family = .dateTime →
      Operands r s w (.text (ascii "UTC")) [.primitive (.text (ascii "UTC"))] w .proceed w
  | iso {x} : s.op = .fromString → Rejected s x →
      Operands r s w (.text x) [.primitive (.text x)] w .range w
  | calendar {xs i u out} : (s.op = .fromString ∨ s.op = .withFields) →
      calendarOrTime s.family = true → represents xs (decide (s.op = .withFields)) s.family = true →
      Made r w xs i u → u.internal i = none →
      Access u i xs (order (decide (s.op = .withFields)) s.family) out →
      Operands r s w (.fields xs) [.object i] u out u
  | amount {xs i u v} : arithmetic s = true →
      Made r w xs i u → ToDuration r u xs i (decide (s.op = .subtract)) v →
      Operands r s w (.fields xs) [.object i] u .proceed v
  | compare {a b i j t u v z} : s.op = .compare → s.family = .duration →
      Made r w a i t → Made r t b j u →
      ToDuration r u a i false v → ToDuration r v b j false z →
      Operands r s w (.pair a b) [.object i,.object j] u .proceed z

variable {S : Type} {w t : World S} {r : Realm} {s : Site} {e : TypeErrorInfo} {form : Form} {out : Stage}

def Prepared (r : Realm) (s : Site) (w : World S) (form : Form) (out : Stage) :=
  ∃ args u v, Operands r s w form args u out v ∧ w.extendsHeap u ∧ u.extendsHeap v

theorem branded (r : Realm) (w : World S) {x : Input}
    (ok : prepare s (.instanceArg x) = some out) : Prepared r s w (.instanceArg x) out := by
  rw [prepare] at ok
  split at ok
  · next yes =>
    cases ok
    rw [Bool.and_eq_true,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq] at yes
    obtain ⟨i,u,made,ready,wu⟩ := TemporalInvalid.new_value r w (x := x) (f := x.family) yes.1
    rcases yes.2 with ⟨diff,same⟩|⟨fromOp,target⟩
    · rw [same] at ready
      obtain ⟨v,copy,uv⟩ := TemporalInvalid.before false ready
      exact ⟨_,_,_,.diff diff same made ready copy,wu,uv⟩
    · exact ⟨_,_,_,.fromSlot fromOp target made ready,wu,World.unchanged _⟩
  · cases ok

theorem primitive (r : Realm) (w : World S) {x : Text}
    (ok : prepare s (.text x) = some out) : Prepared r s w (.text x) out := by
  rw [prepare] at ok
  split at ok
  · next zone =>
    cases ok
    obtain ⟨op,f,rfl⟩ := zone
    exact ⟨_,_,_,.utc op f,World.unchanged _,World.unchanged _⟩
  split at ok
  · next invalid =>
    cases ok
    obtain ⟨op,bad⟩ := invalid
    exact ⟨_,_,_,.iso op (rejectText bad),World.unchanged _,World.unchanged _⟩
  · cases ok

end JsProof.Test262.TemporalTypes
