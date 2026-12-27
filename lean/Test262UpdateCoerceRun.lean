import Test262UpdateCoerceRealm

/-!
The assignment action precedes the optional capture of its expression
result. Both observations are evaluated in the resulting heap.
An assertion on returned data cannot be satisfied by an exception.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.UpdateCoerce
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Update (Operation)


def captured (h : World) (capture : Bool) (v : V) : World :=
  if capture then put h "y" v else h

def expression (h : World) (capture : Bool) (v : V) : Option V :=
  if capture then ObjectBox.lookup h "y" else some v

def Trial.observe (test : Trial) (out : Outcome State V) : Option World := do
  let (result,t) := out
  match result,test.check with
  | .normal v,.result old new _ =>
    let h := captured t test.capture v
    let actual ← expression h test.capture v
    let seen ← old.result
    guard (ObjectBox.strict actual seen)
    let after ← ObjectBox.lookup h "object"
    let want ← new.result
    guard (ObjectBox.strict after want)
    return h
  | .throwValue (.primitive (.text e)),.message msg =>
    guard (decide (e = msg))
    return t
  | .typeError,.typeError => return t
  | _,_ => none

def Trial.run (test : Trial) (h : World) : Option World := do
  let i ← test.shape.install h
  guard (decide (ObjectBox.read i.heap i.receiver (.symbol 11) = some .undef))
  let out ← Objects.Update.run i.actions test.op i.heap
  test.observe out

def Trial.Passed (test : Trial) (h t : World) : Prop :=
  ∃ i out, test.shape.install h = some i ∧
    ObjectBox.read i.heap i.receiver (.symbol 11) = some .undef ∧
    Objects.Update.Executes i.actions test.op i.heap out ∧
    test.observe out = some t

def process (h : World) : List Trial → Option World
  | [] => some h
  | test::more => do process (← test.run h) more

def Program.start (p : Program) : World :=
  let h := put Update.initial "object" .undef
  if p.trials.any Trial.capture then put h "y" .undef else h

def Program.run (p : Program) := process p.start p.trials

def Program.check (p : Program) := !p.trials.isEmpty && p.run.isSome

variable {test : Trial} {h t : World}

theorem expression_value (h : World) (c : Bool) (v : V) :
    expression (captured h c v) c v = some v := by cases c <;> rfl

theorem lookup_value (h : World) (c : Bool) (v : V) :
    ObjectBox.lookup (captured h c v) "object" = ObjectBox.lookup h "object" := by
  cases c <;> rfl

theorem trial_iff : test.run h = some t ↔ test.Passed h t := by
  unfold Trial.run
  constructor
  · intro ok
    obtain ⟨i,setup,next⟩ := unpack ok
    obtain ⟨_,missing,next⟩ := unpack next
    obtain ⟨out,exec,seen⟩ := unpack next
    exact ⟨i,out,setup,of_decide_eq_true (guarded missing),Objects.Update.run_iff.mp exec,seen⟩
  · rintro ⟨i,out,setup,missing,exec,seen⟩
    have ok : (guard (decide (ObjectBox.read i.heap i.receiver (.symbol 11) = some .undef)) :
        Option Unit) = some () := by rw [decide_eq_true missing]; rfl
    exact repack setup (repack ok (repack (Objects.Update.run_iff.mpr exec) seen))

theorem observed {out : Outcome State V} {old new : Update.Expected} {onError : Option Text}
    (e : test.check = .result old new onError)
    (seen : test.observe out = some t) :
    ∃ v u a x b, out = (.normal v,u) ∧ t = captured u test.capture v ∧
      old.result = some a ∧ ObjectBox.strict v a = true ∧
      ObjectBox.lookup u "object" = some x ∧ new.result = some b ∧
      ObjectBox.strict x b = true := by
  obtain ⟨status,u⟩ := out
  unfold Trial.observe at seen
  dsimp only at seen
  rw [e] at seen
  cases status with
  | normal v =>
    dsimp only at seen
    rw [expression_value] at seen
    obtain ⟨_,got,next⟩ := unpack seen
    cases got
    obtain ⟨_,a,next⟩ := unpack next
    obtain ⟨_,same,next⟩ := unpack next
    obtain ⟨_,x,next⟩ := unpack next
    rw [lookup_value] at x
    obtain ⟨_,b,next⟩ := unpack next
    obtain ⟨_,stored,done⟩ := unpack next
    cases done
    exact ⟨_,_,_,_,_,rfl,rfl,a,guarded same,x,b,guarded stored⟩
  | typeError => cases seen
  | throwValue err =>
    cases err <;> try cases seen
    rename_i d
    cases d <;> cases seen

theorem message {out : Outcome State V} {msg : Text}
    (e : test.check = .message msg) (seen : test.observe out = some t) :
    out = (.throwValue (.primitive (.text msg)),t) := by
  obtain ⟨status,u⟩ := out
  unfold Trial.observe at seen
  dsimp only at seen
  rw [e] at seen
  cases status <;> try cases seen
  rename_i err
  cases err <;> try cases seen
  rename_i d
  cases d <;> try cases seen
  obtain ⟨_,matched,done⟩ := unpack seen
  cases done
  cases of_decide_eq_true (guarded matched)
  rfl

theorem type_error {out : Outcome State V}
    (e : test.check = .typeError) (seen : test.observe out = some t) :
    out = (.typeError,t) := by
  obtain ⟨status,u⟩ := out
  unfold Trial.observe at seen
  dsimp only at seen
  rw [e] at seen
  cases status with
  | normal => cases seen
  | typeError => cases seen; rfl
  | throwValue err =>
    cases err <;> try cases seen
    rename_i d
    cases d <;> cases seen
end JsProof.Test262.UpdateCoerce
