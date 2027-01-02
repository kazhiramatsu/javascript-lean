import FlowCallArgumentsDetach

/-!
The delete loop runs the length check even at the terminal test.
One variant short circuits deletion after the first success. The other
always deletes but may skip its typeof observation. The trace records
the resulting heap and both counters.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.CallArgumentsComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff unique)
open Objects (Object ObjectId Heap Key)
open Objects.Assign (indexKey lengthKey)
open Values (Text)
open GeneratorMeta (V num key str flag)
open FunctionReturn (Frame Env enter)
open FunctionResolution (string)
open FunctionResolutionComposition (CasePlan view view_iff after next peeking accessing fetching seeing some_bind)
open CallArguments (Mode State Store make count readKey readAt start)
variable {A B S : Type} {s t u : State} {h g : Store}
  {strict : Bool} {p : CallArguments.Program}

open CallArguments.Loop (Progress input)

def visit (all : Bool) (i : Nat) : Code Progress Unit := .read fun s =>
  if !all && s.flag then .done ()
  else (isolate s.heap (remove i)).bind fun
    | (.normal ok,h) => insist ok
      (if all && s.flag then (atHeap h (indexKey i)).bind fun v =>
          .write ⟨h,decide (v = .undef),s.attempts+1,s.observations+1⟩ (.done ())
       else .write ⟨h,!all,s.attempts+1,s.observations⟩ (.done ()))
    | _ => .blocked "unexpected delete"

theorem visit_eq (all i s) : store (visit all i) s = CallArguments.Loop.visit all i s := by
  rw [visit,store_read,CallArguments.Loop.visit]
  split
  · rfl
  · rw [store_bind,isolate_eq,remove_eq]
    rcases Objects.Deletion.remove s.heap 1 (indexKey i) with _|⟨r,h⟩
    · rfl
    · cases r with
      | normal b =>
        rw [Option.map_some,some_bind,some_bind]
        dsimp only
        cases b with
        | false => rfl
        | true =>
          rw [insist,ite_eq_left rfl,show (guard (true = true) : Option Unit) = some () from rfl,some_bind]
          split
          · rw [store_bind,atHeap_eq]
            unfold readAt
            cases readKey h (indexKey i) <;> rfl
          · rfl
      | _ => rfl

def measured (n : Nat) (x : Code Progress Unit) : Code Progress Unit := .read fun s =>
  (atHeap s.heap lengthKey).bind fun measured => require (measured = num n) x

theorem measured_eq (n x s) : store (measured n x) s =
    ((guard (count s.heap = some (num n)) : Option Unit) >>= fun _ => store x s) := by
  rw [measured,store_read,store_bind,atHeap_eq,count]
  cases readKey s.heap lengthKey with
  | none =>
    rw [guard,ite_eq_right (by intro e; cases e)]; rfl
  | some v =>
    rw [Option.map_some,some_bind,store_require]
    unfold guard
    by_cases same : v = num n
    · rw [ite_eq_left same,ite_eq_left (congrArg some same)]
    · rw [ite_eq_right same,ite_eq_right (fun e => same (Option.some.inj e))]

def walk (all : Bool) (n : Nat) : Nat → Nat → Code Progress Unit
  | 0,i => require (i = n) (measured n (.done ()))
  | r+1,i => require (i < n) (measured n ((visit all i).bind fun _ => walk all n r (i+1)))

theorem walk_eq (all n r i s) :
    store (walk all n r i) s = CallArguments.Loop.walk all n r i s := by
  induction r generalizing i s with
  | zero =>
    rw [walk,store_require,CallArguments.Loop.walk]
    apply continue_eq; intro _
    rw [measured_eq]; rfl
  | succ r ih =>
    rw [walk,store_require,CallArguments.Loop.walk]
    apply continue_eq; intro _
    rw [measured_eq]
    apply continue_eq; intro _
    rw [store_then,visit_eq]
    apply continue_eq; intro t
    exact ih _ _

def initial (strict all : Bool) (args : List V) : Progress := ⟨make strict args,all,0,0⟩

def loop (all : Bool) (args : List V) : Code Progress (List V) :=
  (walk all args.length args.length 0).bind fun _ => .read fun s => .done [flag s.flag]

theorem loop_result {strict all args s vs} :
    Trace (loop all args) (initial strict all args) vs s ↔
      CallArguments.Loop.run strict all args = some s ∧ vs = [flag s.flag] := by
  rw [Trace,trace_iff,loop,resume,walk_eq]
  unfold CallArguments.Loop.run initial
  cases CallArguments.Loop.walk all args.length args.length 0 ⟨make strict args,all,0,0⟩ with
  | none => exact ⟨(fun e => nomatch e),fun ⟨e,_⟩ => nomatch e⟩
  | some t => constructor
              · intro ok; cases ok; exact ⟨rfl,rfl⟩
              · rintro ⟨ok,rfl⟩; cases ok; rfl

theorem loop_eq (strict all args) :
    view (loop all args) (initial strict all args) = CallArguments.loop strict all args := by
  rw [loop,next,walk_eq,CallArguments.loop];rfl

theorem counts (strict a b x y) :
    let args := input a b x y
    (∃ s, Trace (loop false args) (initial strict false args) [flag true] s ∧
      s.attempts = 1 ∧ s.observations = 0 ∧ count s.heap = some (num 4)) ∧
    (∃ s, Trace (loop true args) (initial strict true args) [flag true] s ∧
      s.attempts = 4 ∧ s.observations = 4 ∧ count s.heap = some (num 4)) := by
  obtain ⟨s,first,one,n,q,l,_⟩ := CallArguments.Loop.first strict a b x y
  obtain ⟨t,every,many,k,p,r,_⟩ := CallArguments.Loop.every strict a b x y
  exact ⟨⟨s,loop_result.mpr ⟨first,by rw [one]⟩,n,q,l⟩,
    ⟨t,loop_result.mpr ⟨every,by rw [many]⟩,k,p,r⟩⟩

end JsProof.Test262.CallArgumentsComposition
