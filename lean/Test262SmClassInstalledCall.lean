import Test262SmClassInstalledDescriptor
import ObjectClassConstructor
import ObjectCallbackFrames

/-!
Calls read the selected function off the fresh descriptor. Ordinary and accessor methods are strict and observe that descriptor receiver. A subsequent new consults the method's missing Construct slot before any body execution. The source flag is read only after the fresh TypeError check.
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

def Slot.attributes (s : Slot) : List (String × Bool) :=
  let flags := [("configurable",true),("enumerable",false)]
  match s with
  | .ctor | .method => ("writable",true)::flags
  | .staticMethod => flags++[("writable",true)]
  | _ => flags

def confirm (h : Store) (j : Nat) : List (String × Bool) → Option Unit
  | [] => some ()
  | (k,b)::xs => do
    let () ← verify h j k (flag b)
    confirm h j xs

inductive Confirmed (h : Store) (j : Nat) : List (String × Bool) → Prop
  | nil : Confirmed h j []
  | next : Indexed.read h j (key k) = some (flag b) →
      Confirmed h j xs → Confirmed h j ((k,b)::xs)

theorem confirm_iff {h j xs} : confirm h j xs = some () ↔ Confirmed h j xs := by
  constructor
  · induction xs with
    | nil => intro _;exact .nil
    | cons a xs ih =>
      rcases a with ⟨_,_⟩
      intro ok
      obtain ⟨⟨⟩,read,rest⟩ := unpack ok
      exact .next (verify_iff.mp read) (ih rest)
  · intro ok
    induction ok with
    | nil => rfl
    | next read _ ih => exact repack (verify_iff.mpr read) ih

def Slot.callable (s : Slot) : ClassDefinition.Callable :=
  match s with
  | .ctor => .ordinary
  | _ => .nonConstructor .method

theorem challenge_refuses {s : Slot} (test : s.challenge = true) :
    ¬ ClassDefinition.Constructible s.callable := by
  cases s <;> first | exact ClassDefinition.not_constructor .method | cases test

def call (code : Code) (h : Store) (c : Nat) (s : Slot) : Option Store := do
  if s = .ctor then
    let (_,t) ← construct code h c
    return t
  let b ← code.lookup s
  write h s b

def Called (code : Code) (h : Store) (c : Nat) (s : Slot) (t : Store) :=
  if s = .ctor then ∃ x, Constructed code h c x t
  else ∃ b, code.lookup s = some b ∧ Written h s b t

theorem call_iff {code h c s t} : call code h c s = some t ↔ Called code h c s t := by
  unfold call Called
  by_cases ctor : s = .ctor
  · rw [ite_eq_left ctor,ite_eq_left ctor]
    constructor
    · intro ok
      obtain ⟨⟨x,u⟩,made,done⟩ := unpack ok
      cases done
      exact ⟨x,construct_iff.mp made⟩
    · rintro ⟨_,made⟩
      exact repack (construct_iff.mpr made) rfl
  · rw [ite_eq_right ctor,ite_eq_right ctor]
    constructor
    · intro ok
      obtain ⟨_,lookup,write⟩ := unpack ok
      exact ⟨_,lookup,write_iff.mp write⟩
    · rintro ⟨_,lookup,write⟩
      exact repack lookup (write_iff.mpr write)

def checkNew (h : Store) (j c : Nat) (s : Slot) : Option Unit := do
  if s.challenge then
    let () ← verify h j s.part (.object (s.identifier c))
    guard (!s.callable.constructor)

def Challenge (h : Store) (j c : Nat) (s : Slot) :=
  s.challenge = true → Indexed.read h j (key s.part) = some (.object (s.identifier c)) ∧
    ¬ ClassDefinition.Constructible s.callable ∧
    ∀ e, SmIntrinsicError.Ready e → SmIntrinsicError.Checked .typeError e
      (SmIntrinsicError.next .typeError e)

theorem checkNew_iff {h j c s} : checkNew h j c s = some () ↔ Challenge h j c s := by
  unfold checkNew Challenge
  cases test : s.challenge with
  | false => exact ⟨(fun _ bad => nomatch bad),fun _ => rfl⟩
  | true =>
    have no := challenge_refuses test
    constructor
    · intro ok _
      obtain ⟨⟨⟩,read,_⟩ := unpack ok
      exact ⟨verify_iff.mp read,no,fun _ ready => ready.checked _⟩
    · intro ok
      refine repack (verify_iff.mpr (ok rfl).1) (held ?_)
      cases q : s.callable.constructor with
      | false => rfl
      | true => exact (no (ClassDefinition.constructor_iff.mp q)).elim

def executeCall (code : Code) (h : Store) (j c : Nat) (s : Slot) : Option Store := do
  let () ← confirm h j s.attributes
  let () ← verify h j s.part (.object (s.identifier c))
  let t ← call code h c s
  let () ← checkNew t j c s
  let () ← verify t globalId s.cell (flag true)
  pure t

structure Invoked (code : Code) (h : Store) (j c : Nat) (s : Slot) (t : Store) : Prop where
  flags : Confirmed h j s.attributes
  function : Indexed.read h j (key s.part) = some (.object (s.identifier c))
  ran : Called code h c s t
  refusal : Challenge t j c s
  effect : Indexed.read t globalId (key s.cell) = some (flag true)

theorem executeCall_iff {code h j c s t} :
    executeCall code h j c s = some t ↔ Invoked code h j c s t := by
  constructor
  · intro ok
    obtain ⟨⟨⟩,attrs,ok⟩ := unpack ok
    obtain ⟨⟨⟩,read,ok⟩ := unpack ok
    obtain ⟨_,run,ok⟩ := unpack ok
    obtain ⟨⟨⟩,check,ok⟩ := unpack ok
    obtain ⟨⟨⟩,written,done⟩ := unpack ok
    cases done
    exact ⟨confirm_iff.mp attrs,verify_iff.mp read,call_iff.mp run,
      checkNew_iff.mp check,verify_iff.mp written⟩
  · rintro ⟨attrs,read,run,check,written⟩
    exact repack (confirm_iff.mpr attrs) (repack (verify_iff.mpr read)
      (repack (call_iff.mpr run) (repack (checkNew_iff.mpr check)
      (repack (verify_iff.mpr written) rfl))))

theorem Invoked.strict {code h j c s t} (ok : Invoked code h j c s t) (method : s ≠ .ctor) :
    Get deny h j (key s.part) (.object j) h.nodes.length (.normal (.object (s.identifier c)),h) ∧
    (∀ box global, ArrayCallback.bindThis box global true h (.object j) = some (.object j,h)) ∧
    ∃ b, code.lookup s = some b ∧ Written h s b t := by
  have ran := ok.ran
  rw [Called,ite_eq_right method] at ran
  exact ⟨Indexed.get_data ok.function deny,fun _ _ => rfl,ran⟩

end JsProof.Test262.SmClassInstalled
