import Test262SmSuperOnceControl
import Test262Reflexivity

/-!
A single ordinary base, class evaluations and instance assertions in source order. Every admitted case creates exactly one fresh ReferenceError. One case catches it inside the constructor.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperOnce
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)



open SmIntrinsicError (Checked Ready)
open FunctionNew (Store deny)
open TargetSuper (State Build)

open SmIntrinsicError (next)
open TryCatch (World)

def base := FunctionNew.start.nodes.length+1
def parent : ClassDefinition.Parent := ⟨base,some FunctionNew.start.nodes.length⟩

def valid (h : Store) :=
  match TargetSuper.inherited h base with
  | some (.normal (.object p),_) => decide (p = FunctionNew.start.nodes.length)
  | _ => false

theorem valid_iff {h} : valid h = true ↔ TargetSuper.extendsFrom h base FunctionNew.start.nodes.length := by
  unfold valid
  constructor
  · intro ok
    cases found : TargetSuper.inherited h base with
    | none => rw [found] at ok;cases ok
    | some pair =>
      rw [found] at ok
      cases pair with
      | mk c t =>
        cases c with
        | normal v =>
          cases v with
          | object i =>
            have eq : i = FunctionNew.start.nodes.length := of_decide_eq_true ok
            cases SmSuperDispatch.unchanged (get_iff.mpr found)
            rw [eq] at found
            exact TargetSuper.heritage found
          | _ => cases ok
        | _ => cases ok
  · intro ext
    unfold TargetSuper.inherited
    rw [get_iff.mp ext.2]
    exact decide_eq_true rfl

def child (h : Store) (x : Case) := TargetSuper.fresh parent x.name 0 h

def step (v : Nat) (h : Store) (x : Case) : Option Store := do
  guard (valid h)
  start (h.nodes.length+1) base v (child h x) x.body

structure Step (v : Nat) (h : Store) (a : World) (x : Case) (u : Store) : Prop where
  extendsBase : TargetSuper.extendsFrom h base FunctionNew.start.nodes.length
  executed : Body (h.nodes.length+1) base v a (child h x) u x.body

theorem Step.installed {v h a x u} (_done : Step v h a x u) :
    h.node h.nodes.length = none ∧ h.node (h.nodes.length+1) = none ∧
    (child h x).node h.nodes.length =
      some (TargetSuper.proto parent.proto (h.nodes.length+1)) ∧
    (child h x).node (h.nodes.length+1) =
      some (TargetSuper.constructor x.name 0 base h.nodes.length) ∧
    ∀ i o, h.node i = some o → (child h x).node i = some o :=
  TargetSuper.materialized parent x.name 0 h

theorem step_iff {v h a x u} (ready : Ready a) :
    step v h x = some u ↔ Step v h a x u := by
  constructor
  · intro ok
    obtain ⟨_,hit,done⟩ := unpack ok
    exact ⟨valid_iff.mp (guarded hit),(start_iff ready).mp done⟩
  · intro yes
    refine repack (x:=()) ?_ ((start_iff ready).mpr yes.executed)
    rw [valid_iff.mpr yes.extendsBase];rfl

def run (v : Nat) (h : Store) : List Case → Option Store
  | [] => some h
  | x::xs => do run v (← step v h x) xs

inductive Trace (v : Nat) : Store → World → List Case → Store → World → Prop
  | nil : Trace v h a [] h a
  | more : Step v h a x u → Trace v u (next .reference a) xs t b → Trace v h a (x::xs) t b

theorem run_iff {v h a xs t} (ready : Ready a) :
    run v h xs = some t ↔ ∃ b, Trace v h a xs t b := by
  induction xs generalizing h a with
  | nil =>
    constructor
    · intro yes;cases yes;exact ⟨_,.nil⟩
    · rintro ⟨_,trace⟩;cases trace;rfl
  | cons x xs ih =>
    constructor
    · intro ok
      obtain ⟨_,call,tail⟩ := unpack ok
      obtain ⟨_,rest⟩ := (ih (ready.after _)).mp tail
      exact ⟨_,.more ((step_iff ready).mp call) rest⟩
    · rintro ⟨_,trace⟩
      cases trace with
      | more call rest =>
        exact repack ((step_iff ready).mpr call) ((ih (ready.after _)).mpr ⟨_,rest⟩)

theorem Trace.errors {v h a xs t b} (run : Trace v h a xs t b) :
    b.nodes.length = a.nodes.length+xs.length ∧ ∀ i o, a.node i = some o → b.node i = some o := by
  induction run with
  | nil => exact ⟨rfl,fun _ _ hit => hit⟩
  | @more _ _ a _ _ _ _ _ _ ih =>
    refine ⟨?_,fun _ _ hit => ih.2 _ _ (Heap.allocate_preserves hit _)⟩
    rw [ih.1,next,Heap.allocate]
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.add_assoc]
    rw [Nat.add_comm 1,Nat.zero_add]

def approved (p : Program) := (run p.value (FunctionNew.prepared p.base) p.tests).isSome
def Runs (p : Program) := ∃ t b,
  Trace p.value (FunctionNew.prepared p.base) HarnessSelf.initial p.tests t b

theorem approved_iff {p} : approved p = true ↔ Runs p := by
  constructor
  · intro yes
    unfold approved at yes
    cases result : run p.value (FunctionNew.prepared p.base) p.tests with
    | none => rw [result] at yes;cases yes
    | some _ => exact ⟨_,(run_iff SmIntrinsicError.initial).mp result⟩
  · rintro ⟨_,_,trace⟩
    unfold approved
    rw [(run_iff SmIntrinsicError.initial).mpr ⟨_,trace⟩]
    rfl

def Pass (strict : Bool) (source : String) :=
  ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ Runs p

theorem verified {raw header body : String} {ts p}
    (bind : raw = header ++ body) (comment : headerOK header = true)
    (tokens : lex body = .ok ts) (parsed : parse ts = some p)
    (ok : approved p = true) (strict : Bool) :
    Pass strict (script strict raw) :=
  ⟨ts,p,lexedWith lex bind comment tokens strict,parsed,approved_iff.mp ok⟩

theorem Pass.replay (ok : Pass strict source) :
    ∃ ts p, LexedWith lex strict source ts ∧ parse ts = some p ∧ approved p = true := by
  obtain ⟨ts,p,spelling,read,checked⟩ := ok
  exact ⟨ts,p,spelling,read,approved_iff.mpr checked⟩

end JsProof.Test262.SmSuperOnce
