import Test262SmClassInstalledSyntax
import ObjectArrayLiteralStep
import ObjectGeneratorValidate

/-!
The generator yields in source order and signals done separately. Each pull transitions through executing, allocates its result and writes the element on the destination array before resuming. The result proof is generic in the remaining sequence.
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

structure Pause where
  heap : Store
  phase : Generator.Phase
  rest : List Text

def running (s : Pause) : Pause := {s with phase:=.executing}
def putResult (h : Store) (v : V) (done : Bool) (phase : Generator.Phase) (xs : List Text) :
    Objects.Completion Nat × Pause :=
  let (j,t) := IteratorResult.create h 0 v done
  (.normal j,⟨t,phase,xs⟩)

def turn (s : Pause) :=
  match s.rest with
  | [] => putResult s.heap .undef true .completed []
  | x::xs => putResult s.heap (.primitive (.text x)) false .suspendedYield xs

def steps (receiver : Nat) : Generator.Steps Unit (List Text) Pause Nat where
  slot s i := if i = receiver then .present () s.phase s.rest else .noState
  start s _ := some (turn (running s))
  done s _ := some (putResult s.heap .undef true .completed [])

theorem active {r : Nat} {s : Pause} (live : s.phase ≠ .completed)
    (paused : s.phase ≠ .executing) :
    Generator.Resumed (steps r) s () (.object r) (turn (running s)) := by
  refine .enter (g:=⟨r,s.phase,s.rest⟩) ⟨rfl,?_,paused⟩ live rfl
  change (if r = r then _ else _) = _
  rw [ite_eq_left rfl]

theorem blocked (r : Nat) (s : Pause) :
    Generator.Resumed (steps r) (running s) () (.object r) (.typeError,running s) := by
  refine .denied ?_
  rintro ⟨⟨i,p,t⟩,eq,slot,allowed⟩
  change Value.object r = Value.object i at eq
  cases eq
  have key : (steps r).slot (running s) r = .present () .executing s.rest := by
    change (if r = r then _ else _) = _
    rw [ite_eq_left rfl];rfl
  cases key.symm.trans slot
  exact allowed rfl

def spread (r a n : Nat) (h : Store) (_phase : Generator.Phase) : List Text → Option Store
  | [] => do
    let (j,t) := IteratorResult.create h 0 .undef true
    let () ← verify t j "done" (flag true)
    pure t
  | x::xs => do
    let v : V := .primitive (.text x)
    let (j,t) := IteratorResult.create h 0 v false
    let () ← verify t j "done" (flag false)
    let () ← verify t j "value" v
    let u ← Arrays.insertAtEnd t a n v
    spread r a (n+1) u .suspendedYield xs

inductive Spread (r a : Nat) : Nat → Store → Generator.Phase → List Text → Store → Prop
  | stop : Generator.Resumed (steps r) ⟨h,p,[]⟩ () (.object r)
      (.normal j,⟨t,.completed,[]⟩) →
      IteratorResult.Created h 0 .undef true j t →
      Indexed.read t j (key "done") = some (flag true) → Spread r a n h p [] t
  | next : Generator.Resumed (steps r) ⟨h,p,x::xs⟩ () (.object r)
      (.normal j,⟨t,.suspendedYield,xs⟩) →
      IteratorResult.Created h 0 (.primitive (.text x)) false j t →
      Indexed.read t j (key "done") = some (flag false) →
      Indexed.read t j (key "value") = some (.primitive (.text x)) →
      Arrays.insertAtEnd t a n (.primitive (.text x)) = some u →
      Spread r a (n+1) u .suspendedYield xs z → Spread r a n h p (x::xs) z

def Suspended (p : Generator.Phase) := p ≠ .completed ∧ p ≠ .executing

theorem yielded : Suspended .suspendedYield := ⟨(fun bad => nomatch bad),(fun bad => nomatch bad)⟩

theorem performed {r a n h p xs z} (live : Suspended p)
    (ok : spread r a n h p xs = some z) : Spread r a n h p xs z := by
  induction xs generalizing h p n with
  | nil =>
    obtain ⟨⟨⟩,read,done⟩ := unpack ok
    cases done
    exact .stop (j:=h.nodes.length) (active (s:=⟨h,p,[]⟩) live.1 live.2)
      (IteratorResult.created h 0 .undef true) (verify_iff.mp read)
  | cons x xs ih =>
    obtain ⟨⟨⟩,first,ok⟩ := unpack ok
    obtain ⟨⟨⟩,value,ok⟩ := unpack ok
    obtain ⟨_,append,ok⟩ := unpack ok
    exact .next (j:=h.nodes.length) (active (s:=⟨h,p,x::xs⟩) live.1 live.2)
      (IteratorResult.created h 0 _ false) (verify_iff.mp first)
      (verify_iff.mp value) append (ih yielded ok)

theorem Spread.replay {r a n h p xs z} (ok : Spread r a n h p xs z) (live : Suspended p) :
    spread r a n h p xs = some z := by
  induction ok with
  | @stop h p j t n resume _ read =>
    have eq := resume.unique (active (s:=⟨h,p,[]⟩) live.1 live.2)
    cases eq
    exact repack (verify_iff.mpr read) rfl
  | @next h p x xs j t n u z resume _ first value append _ ih =>
    have eq := resume.unique (active (s:=⟨h,p,x::xs⟩) live.1 live.2)
    cases eq
    exact repack (verify_iff.mpr first) (repack (verify_iff.mpr value) (repack append (ih yielded)))

theorem Spread.writes {r a n h p x xs z} (ok : Spread r a n h p (x::xs) z) :
    ∃ j t u, IteratorResult.Created h 0 (.primitive (.text x)) false j t ∧
      Arrays.Inserted t a n (.primitive (.text x)) u ∧ Spread r a (n+1) u .suspendedYield xs z := by
  cases ok with
  | next _ result _ _ add rest => exact ⟨_,_,_,result,Arrays.inserted add,rest⟩

end JsProof.Test262.SmClassInstalled
