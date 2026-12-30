import Test262SmSuperDispatchBase

/-!
No outcome outside the modeled fragment counts as a TypeError. Failed calls must resolve to Math.sin or Function.prototype. Every comparison reads the result through the actual instance and ordinary Get.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmSuperDispatch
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

def use (s : RealmState) (target : Option String) : Option (RealmState × Nat × Form) := do
  match target with
  | none =>
    let u := s.insert "" ⟨1,none⟩ (.child .implicit)
    pure (u,s.heap.nodes.length+1,.implicit)
  | some name =>
    let (i,form) ← s.derived name
    pure (s,i,form)

def dispatch (s : RealmState) (i : Nat) (form : Form) : Receipt :=
  invoke (plan s i) form [] i ⟨s.heap,none⟩

def caught (s : RealmState) : RealmState :=
  {s with errors:=SmIntrinsicError.next .typeError s.errors,probes:=s.probes+1,last:=.undef}

def raisesType (s : RealmState) (x : Option String) : Option RealmState := do
  let (u,i,m) ← use s x
  let (.stopped .invalid .invalid,_) := dispatch u i m | none
  pure (caught u)

def Rejects (s : RealmState) (x : Option String) (t : RealmState) :=
  ∃ u i m, use s x = some (u,i,m) ∧
    Invoked (plan u i) m [] i ⟨u.heap,none⟩ (.stopped .invalid .invalid,⟨u.heap,none⟩) ∧
    Checked .typeError s.errors t.errors ∧ t = caught u

theorem use_errors {s x u i m} (ok : use s x = some (u,i,m)) :
    u.errors = s.errors ∧ u.probes = s.probes := by
  cases x with
  | none => cases ok;exact ⟨rfl,rfl⟩
  | some name =>
    obtain ⟨⟨_,_⟩,_,done⟩ := unpack ok
    cases done
    exact ⟨rfl,rfl⟩

theorem reject_iff {s x t} (ready : Ready s.errors) :
    raisesType s x = some t ↔ Rejects s x t := by
  constructor
  · intro ok
    obtain ⟨⟨u,i,m⟩,hit,complete⟩ := unpack ok
    dsimp only at complete
    cases e : dispatch u i m with
    | mk r a =>
      rw [e] at complete
      cases r with
      | stopped stage why =>
        cases stage <;> cases why <;> cases complete
        have inv := invoke_iff.mp e
        have noChange := (nonconstructor inv).1
        cases noChange
        refine ⟨_,_,_,hit,inv,?_,rfl⟩
        rw [← (use_errors hit).1]
        rw [← (use_errors hit).1] at ready
        exact ready.checked .typeError
      | _ => cases complete
  · rintro ⟨u,i,m,hit,inv,_,rfl⟩
    refine repack hit ?_
    dsimp only
    rw [dispatch,invoke_iff.mpr inv]
    rfl

theorem Rejects.reason {s x t} (ok : Rejects s x t) :
    ∃ u i m o f, use s x = some (u,i,m) ∧ u.heap.node i = some o ∧
      o.prototype = some f ∧ (f = sin ∨ f = 1) ∧ t.heap = u.heap := by
  obtain ⟨u,i,m,hit,inv,_,rfl⟩ := ok
  obtain ⟨f,o,node,link,kind⟩ := (nonconstructor inv).2
  exact ⟨u,i,m,o,f,hit,node,link,bad_iff.mp kind,rfl⟩

def measured (s : RealmState) (t : State) :=
  {s with heap:=t.heap,probes:=s.probes+1,last:=.undef}

def compare (s : RealmState) (name : String) (n : Nat) : Option RealmState := do
  let (f,m) ← s.derived name
  let (.normal i,t) := dispatch s f m | none
  let some (.normal v,_) := Objects.get deny t.heap i (key "base") (.object i) t.heap.nodes.length
    | none
  guard (Properties.same v (num n))
  pure (measured s t)

def Observed (s : RealmState) (name : String) (n : Nat) (u : RealmState) :=
  ∃ f m i t v, s.derived name = some (f,m) ∧
    Invoked (plan s f) m [] f ⟨s.heap,none⟩ (.normal i,t) ∧
    Get deny t.heap i (key "base") (.object i) t.heap.nodes.length (.normal v,t.heap) ∧
    Properties.same v (num n) = true ∧ u = measured s t

theorem unchanged {h i k v u} (ran : Get deny h i k (.object i) h.nodes.length (.normal v,u)) :
    u = h := by
  obtain ⟨hit,_,step⟩ := ran
  generalize hit.map Found.descriptor = d at step
  cases step <;> rfl

theorem observed_iff {s x n u} : compare s x n = some u ↔ Observed s x n u := by
  constructor
  · intro ok
    obtain ⟨⟨f,m⟩,found,done⟩ := unpack ok
    dsimp only at done
    cases call : dispatch s f m with
    | mk r t =>
      rw [call] at done
      cases r with
      | normal i =>
        dsimp only at done
        cases hit : Objects.get deny t.heap i (key "base") (.object i) t.heap.nodes.length with
        | none => rw [hit] at done;cases done
        | some pair =>
          rw [hit] at done
          cases pair with
          | mk c w =>
            cases c with
            | normal v =>
              obtain ⟨_,test,measured⟩ := unpack done
              cases measured
              have read := Objects.get_iff.mpr hit
              cases unchanged read
              exact ⟨f,m,i,t,v,found,invoke_iff.mp call,read,ScopeEval.allowed test,rfl⟩
            | _ => cases done
      | _ => cases done
  · rintro ⟨f,m,i,t,v,found,call,read,same,rfl⟩
    refine repack found ?_
    dsimp only
    rw [dispatch,invoke_iff.mpr call]
    dsimp only
    rw [Objects.get_iff.mp read]
    refine repack (x:=()) ?_ rfl
    rw [same];rfl

end JsProof.Test262.SmSuperDispatch
