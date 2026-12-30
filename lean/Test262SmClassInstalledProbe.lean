import Test262SmClassInstalledCall

/-!
After the setter effect, a second own descriptor lookup produces a different object. The deepEqual proof covers the enumerable getter, setter, configurable and enumerable fields. A separate projection threads the fresh TypeError allocations through all five checks.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassInstalled
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held)

open SmClassPrototype (same endCheck verify verify_iff deep deep_iff)

def again (h : Store) (j c : Nat) (s : Slot) : Option Store := do
  if s = .setter then
    let () ← verify h c "prototype" (.object (s.target c))
    let (k,t) ← descriptorOf h c s
    guard (decide (j ≠ k))
    let () ← deep t j k
    return t
  pure h

def Again (h : Store) (j c : Nat) (s : Slot) (u : Store) :=
  if s = .setter then
    Indexed.read h c (key "prototype") = some (.object (s.target c)) ∧
    ∃ k, DescriptorOf h c s k u ∧ j ≠ k ∧ SmClassPrototype.Deep u j k
  else u = h

theorem again_iff {h j c s u} : again h j c s = some u ↔ Again h j c s u := by
  unfold again Again
  by_cases setter : s = .setter
  · rw [ite_eq_left setter,ite_eq_left setter]
    constructor
    · intro ok
      obtain ⟨⟨⟩,read,ok⟩ := unpack ok
      obtain ⟨⟨k,t⟩,got,ok⟩ := unpack ok
      obtain ⟨_,fresh,ok⟩ := unpack ok
      obtain ⟨⟨⟩,cmp,done⟩ := unpack ok
      cases done
      exact ⟨verify_iff.mp read,k,descriptor_iff.mp got,of_decide_eq_true (guarded fresh),
        deep_iff.mp cmp⟩
    · rintro ⟨read,k,got,fresh,cmp⟩
      exact repack (verify_iff.mpr read) (repack (descriptor_iff.mpr got)
        (repack (held (decide_eq_true fresh)) (repack (deep_iff.mpr cmp) rfl)))
  · rw [ite_eq_right setter,ite_eq_right setter]
    constructor
    · intro ok;cases ok;rfl
    · intro ok;cases ok;rfl

def probe (code : Code) (c : Nat) (h : Store) (s : Slot) : Option Store := do
  let a ← prior code c h s
  let (j,b) ← descriptorOf a c s
  let t ← executeCall code b j c s
  again t j c s

def Probed (code : Code) (c : Nat) (h : Store) (s : Slot) (z : Store) :=
  ∃ a j b t, Prior code c h s a ∧ DescriptorOf a c s j b ∧ Invoked code b j c s t ∧
    Again t j c s z

theorem probe_iff {code c h s z} : probe code c h s = some z ↔ Probed code c h s z := by
  constructor
  · intro ok
    obtain ⟨_,before,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,got,ok⟩ := unpack ok
    obtain ⟨_,ran,done⟩ := unpack ok
    exact ⟨_,_,_,_,prior_iff.mp before,descriptor_iff.mp got,executeCall_iff.mp ran,again_iff.mp done⟩
  · rintro ⟨_,_,_,_,before,got,ran,done⟩
    exact repack (prior_iff.mpr before) (repack (descriptor_iff.mpr got)
      (repack (executeCall_iff.mpr ran) (again_iff.mpr done)))

def probes (code : Code) (c : Nat) (h : Store) : List Slot → Option Store
  | [] => some h
  | s::ss => do probes code c (← probe code c h s) ss

inductive Probes (code : Code) (c : Nat) : Store → List Slot → Store → Prop
  | nil : Probes code c h [] h
  | next : Probed code c h s t → Probes code c t ss u → Probes code c h (s::ss) u

theorem probes_iff {code c h ss z} : probes code c h ss = some z ↔ Probes code c h ss z := by
  constructor
  · induction ss generalizing h with
    | nil => intro ok;cases ok;exact .nil
    | cons s ss ih =>
      intro ok
      obtain ⟨_,hit,rest⟩ := unpack ok
      exact .next (probe_iff.mp hit) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next hit _ ih => exact repack (probe_iff.mpr hit) ih

def errors (h : TryCatch.World) : List Slot → TryCatch.World
  | [] => h
  | s::ss => errors (if s.challenge then SmIntrinsicError.next .typeError h else h) ss

inductive Throws : TryCatch.World → List Slot → TryCatch.World → Prop
  | stop : Throws e [] e
  | skip : s.challenge = false → Throws e ss u → Throws e (s::ss) u
  | hit : s.challenge = true → SmIntrinsicError.Checked .typeError e t → Throws t ss u →
      Throws e (s::ss) u

theorem Probes.checked {code c h ss z} (ok : Probes code c h ss z) {e}
    (ready : SmIntrinsicError.Ready e) :
    Throws e ss (errors e ss) ∧ SmIntrinsicError.Ready (errors e ss) := by
  induction ok generalizing e with
  | nil => exact ⟨.stop,ready⟩
  | @next h s t ss u seen _ ih =>
    obtain ⟨_,_,_,_,_,_,called,_⟩ := seen
    rw [errors]
    cases q : s.challenge with
    | false => exact ⟨.skip q (ih ready).1,(ih ready).2⟩
    | true =>
      have neck := ih (ready.after .typeError)
      exact ⟨.hit q ((called.refusal q).2.2 _ ready) neck.1,neck.2⟩

end JsProof.Test262.SmClassInstalled
