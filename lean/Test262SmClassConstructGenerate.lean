import Test262SmClassConstructRead
import ObjectGeneratorValidate

/-!
The generator method creates a suspended activation. Only the validated next call enters it and allocates the completed iterator result. Re-entry fails and later requests receive fresh undefined results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassConstruct
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open SmSuperSpread (cls)

open SmSuperDispatch (number)

open Objects.Iteration
open SmClassMembers (Entry Constructor Definition Body Defined define define_iff dataFn dataFn_iff held same endCheck)


structure Activation where
  heap : Store
  phase : Generator.Phase

def done (s : Activation) (v : V) : Objects.Completion Nat × Activation :=
  let a := IteratorResult.create s.heap 0 v true
  (.normal a.1,⟨a.2,.completed⟩)

def running (s : Activation) : Activation := {s with phase:=.executing}

def transition (i n : Nat) : Generator.Steps Unit Unit Activation Nat where
  slot s j := if i = j then .present () s.phase () else .noState
  start s _ := some (done (running s) (num n))
  done s _ := some (done s .undef)

theorem resume (i n : Nat) (h : Store) :
    let s : Activation := ⟨h,.suspendedStart⟩
    let c : Activation := ⟨h,.completed⟩
    Generator.Resumed (transition i n) s () (.object i) (done (running s) (num n)) ∧
    Generator.Resumed (transition i n) (running s) () (.object i) (.typeError,running s) ∧
    Generator.Resumed (transition i n) c () (.object i) (done c .undef) := by
  have slot (s : Activation) :
      (transition i n).slot s i = .present () s.phase () := by
    change (if i = i then _ else _) = _
    rw [ite_eq_left rfl]
  refine ⟨.enter (g:=⟨i,.suspendedStart,()⟩) ⟨rfl,slot _,fun bad => nomatch bad⟩ (fun bad => nomatch bad) rfl,
    .denied ?_,.closed (g:=⟨i,.completed,()⟩) ⟨rfl,slot _,fun bad => nomatch bad⟩ rfl rfl⟩
  rintro ⟨⟨addr,phase,ctx⟩,eq,lookup,ready⟩
  change Value.object i = Value.object addr at eq
  cases eq
  cases (slot _).symm.trans lookup
  exact ready rfl

def instanceObject (p : Nat) : Object := {prototype:=some p}

def emit (h : Store) (p n : Nat) :=
  IteratorResult.create (h.allocate (instanceObject p)).2 0 (num n) true

def generate (h : Store) (f n expected : Nat) : Option Store := do
  let p ← dataFn h f (key "prototype")
  let a := h.allocate (instanceObject p)
  guard (SmSuperSpread.method a.2 a.1 (key "next") 10)
  let (.normal j,t) ← Generator.resume (transition a.1 n) ⟨a.2,.suspendedStart⟩ () (.object a.1) | none
  let v ← Indexed.read t.heap j IteratorResult.valueKey
  guard (HarnessSelf.equal v (num expected))
  pure t.heap

def Generated (h : Store) (f n expected : Nat) (t : Store) :=
  ∃ p, Indexed.read h f (key "prototype") = some (.object p) ∧
    let a := h.allocate (instanceObject p)
    let j := (emit h p n).1
    h.node a.1 = none ∧ a.2.node a.1 = some (instanceObject p) ∧
    Indexed.read a.2 a.1 (key "next") = some (.object 10) ∧
    Generator.Resumed (transition a.1 n) ⟨a.2,.suspendedStart⟩ () (.object a.1)
      (.normal j,⟨t,.completed⟩) ∧
    IteratorResult.Created a.2 0 (num n) true j t ∧
    Indexed.read t j IteratorResult.valueKey = some (num expected)

theorem generate_iff {h f n expected t} : generate h f n expected = some t ↔ Generated h f n expected t := by
  constructor
  · intro ok
    obtain ⟨p,proto,body⟩ := unpack ok
    obtain ⟨_,next,rest⟩ := unpack body
    obtain ⟨r,ran,tail⟩ := unpack rest
    let a := h.allocate (instanceObject p)
    cases Option.some.inj (ran.symm.trans (Generator.resume_iff.mpr (resume a.1 n a.2).1))
    obtain ⟨v,read,test⟩ := unpack tail
    obtain ⟨_,checked,eq⟩ := unpack test
    cases eq
    cases (HarnessSelf.same_iff _ _).mp (guarded checked)
    exact ⟨p,dataFn_iff.mp proto,h.allocate_fresh _,h.node_allocate _,
      SmSuperSpread.method_iff.mp (guarded next),(resume _ _ _).1,
      IteratorResult.created _ _ _ _,read⟩
  · rintro ⟨p,proto,_,_,next,ran,_,read⟩
    exact repack (dataFn_iff.mpr proto)
      (repack (held (SmSuperSpread.method_iff.mpr next))
        (repack (Generator.resume_iff.mpr ran) (repack read
          (repack (held ((HarnessSelf.same_iff _ _).mpr rfl)) rfl))))

theorem Generated.returns {h f n expected t} (ok : Generated h f n expected t) :
    num n = num expected := by
  obtain ⟨_,_,_,_,_,_,made,read⟩ := ok
  have pos : 1 ≤ t.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (Heap.node_lt made.2.1)
  have before := get_iff.mp (((made.reads deny).1).mono pos)
  have after := get_iff.mp (Indexed.get_data read deny)
  exact Objects.Completion.normal.inj (Prod.mk.inj (Option.some.inj (before.symm.trans after))).1

end JsProof.Test262.SmClassConstruct
