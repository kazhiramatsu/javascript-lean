import Test262ComputedPowerStore

/-!
ES2025 ordinary [[Get]] and [[Set]] in both caller modes. A successful setter call discards its returned Number. Simple assignment therefore yields its original RHS.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedPower
open Values (Number Datum Text)
open Objects (Key Object Descriptor Found Heap Outcome)
open Classes.DecimalKeys (Fixed splitBind)

def invoke (m : Member) (setter : Bool) (args : List Val) (h : Store) :
    Outcome Unit Val :=
  match m,setter,args with
  | .pair _ n,true,[_] => (.normal (number n),h)
  | .method n,false,[] | .arrow n,false,[] | .pair n _,false,[] => (.normal (number n),h)
  | _,_,_ => (.typeError,h)

/-- Only the supplied constant closures are callable. The table also
checks the receiver before dispatch, so using a prototype in place of the
original instance fails rather than silently passing a constant result. -/
def calls (p : Layout) : Objects.Calls Unit := fun id self args h =>
  match id,self with
  | 3,.object 0 => invoke p.instanceMember false args h
  | 4,.object 0 => invoke p.instanceMember true args h
  | 5,.object 2 => match p.staticMember with
    | some m => invoke m false args h
    | none => (.typeError,h)
  | 6,.object 2 => match p.staticMember with
    | some m => invoke m true args h
    | none => (.typeError,h)
  | _,_ => (.typeError,h)

theorem dispatch {p : Layout} {st m} (present : p.member st = some m)
    (setter : Bool) (args : List Val) (h : Store) :
    calls p (code st setter) (.object (receiver st)) args h = invoke m setter args h := by
  obtain ⟨i,s⟩ := p
  cases st with
  | false =>
    change some i = some m at present
    cases present
    cases setter <;> rfl
  | true =>
    change s = some m at present
    subst s
    cases setter <;> rfl

def perform (call : Objects.Calls Unit) (h : Store) (base : Nat) (k : Key) :
    Operation → Option (Outcome Unit Val)
  | .read => Objects.get call h base k (.object base) 2
  | .call => do
    let (.normal (.object id),next) ← Objects.get call h base k (.object base) 2 | none
    pure (call id (.object base) [] next)
  | .write rhs => Objects.strictSet call h base k (number rhs) (.object base) 2

def Layout.Valid (p : Layout) :=
  p.staticMember = none → p.instanceMember.inherited = false

/-- The lookup theorem and the dispatch table imply the exact result and
heap of the whole property expression, not just a successful key lookup. -/
theorem performed {p : Layout} {m : Member} {st op v} (valid : p.Valid)
    (present : p.member st = some m) (result : m.result op = some v) (k : Key) :
    perform (calls p) (initialized p k) (receiver st) k op =
      some (.normal (number v),initialized p k) := by
  have found := lookup k present valid
  have called := dispatch present
  cases op with
  | read =>
    rw [perform,Objects.get,found]
    cases m <;> cases result
    · rfl
    · change some (calls p (code st false) (.object (receiver st)) [] _) = _
      rw [called]; rfl
  | call =>
    rw [perform,Objects.get,found]
    cases m <;> cases result
    all_goals
      change some (calls p (code st false) (.object (receiver st)) [] _) = _
      rw [called]; rfl
  | write rhs =>
    rw [perform,Objects.strictSet,Objects.set,found]
    cases m <;> cases result
    change Option.map (Objects.strictResult (number v)) (some
      (Objects.Outcome.map (fun _ => true)
        (calls p (code st true) (.object (receiver st)) [number v] _))) = _
    rw [called]; rfl

theorem observed {p : Layout} {a} (valid : p.Valid) (ok : verify p a = true) (k : Key) :
    perform (calls p) (initialized p k) (receiver a.isStatic) k a.operation =
      some (.normal (number a.expected),initialized p k) := by
  obtain ⟨m,sel,result⟩ := splitBind (of_decide_eq_true ok : p.result a = some a.expected)
  exact performed valid sel result k

end JsProof.Test262.ComputedPower
