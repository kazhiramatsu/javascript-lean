import FlowClassConfirm
import FlowClassStringArguments
import Test262RegExpMatchGate

/-! Resolve each lookup with [[Get]] on its actual receiver. The
    descriptor model guarantees that successful reads on this path keep
    the heap. The throwing getter has no accepted read. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegExpMatch.AccessFlow
open Objects
open Flow (Runs)
open Flow.Linear (effect sequence fetch insist machine emit)
open Flow.Linear.Query (Reads)
open Flow.Linear.Gate (receiving allowed allow found given)
open Flow.Linear.Commands (receipt)
open Values (Text Datum Number)
open StringScripts (World)
open StringScripts.StringFlow (Code V get get_effect fires fire)
open Flow.Linear (Confirms expectTrue effect_of_implements)

def load (i : ObjectId) (k : Key) : Code V :=
  (get i k).bind fun
  | .normal v => .done v
  | _ => .blocked "abrupt property read"

theorem load_effect (i k h) : effect (load i k) h = StringMutation.read h i k := by
  rw [load,StringMutation.read]
  apply receiving (get_effect i k h)
  intro status t
  cases status <;> rfl

theorem reads {i k v h t} :
    Runs machine (load i k) h v t ↔ Get StringScripts.getter h i k (.object i) 3 (.normal v,t) := by
  rw [Flow.Linear.runs_iff,load_effect,StringMutation.read_iff]

def check (x : Lookup) : Code Unit :=
  (load x.base x.key).bind fun v => expectTrue (decide (x.value = v))

theorem check_effect (x h) : Confirms h (check x) (x.check h) := by
  rw [Confirms,check,sequence,load_effect,Lookup.check]
  cases eq : StringMutation.read h x.base x.key with
  | none => rfl
  | some pair =>
    rcases pair with ⟨v,t⟩
    cases RegExpExecReuse.preserved eq
    exact Confirms.test _ _

theorem checked {x : Lookup} {h} : x.check h = true ↔ Lookup.Read x h := by
  constructor
  · exact Lookup.read
  · intro hit
    rw [Lookup.check,StringMutation.read_iff.mpr hit]
    exact decide_eq_true rfl

def path : List Lookup → Code Unit
  | [] => .done ()
  | x :: xs => (check x).bind fun _ => path xs

theorem path_effect (xs h) : Confirms h (path xs) (resolve h xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (check_effect x h).conj ih

theorem resolves {h xs} : resolve h xs = true ↔ Resolved h xs := by
  refine ⟨resolved,?_⟩
  intro ok
  induction ok with
  | nil => rfl
  | cons head _ tail => rw [resolve,checked.mpr head,tail]; rfl

def assign (i : ObjectId) (k : Key) (v : V) : Code Unit :=
  (Flow.OrdinaryAccess.set fire i k v (.object i) 3).bind fun
  | .normal true => .done ()
  | _ => .blocked "assignment failed"

theorem assign_effect (i k v h) :
    effect (assign i k v) h = (RegExpMatchReject.put h i k v).map receipt := by
  rw [assign,RegExpMatchReject.put]
  apply Flow.Linear.Gate.value (effect_of_implements
    (Flow.OrdinaryAccess.set_iff fires i k v (.object i) 3) h)
  intro result t
  rcases result with (_|_)|_|_ <;> rfl

theorem assigned {h i k v t} : RegExpMatchReject.put h i k v = some t ↔
    Objects.Set StringScripts.getter h i k v (.object i) 3 (.normal true,t) := by
  refine ⟨RegExpMatchReject.written,?_⟩
  intro yes
  rw [RegExpMatchReject.put,Objects.set_iff.mp yes]
  rfl

end JsProof.Test262.RegExpMatch.AccessFlow
