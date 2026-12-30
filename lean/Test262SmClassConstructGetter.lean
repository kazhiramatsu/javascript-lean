import Test262SmClassConstructCall

/-!
Each new expression creates a fresh object linked to the class prototype. The answer access is proved by Search.parent, Search.own and Read.getter with the instance as receiver.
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


open SmClassMembers (Closure)
abbrev protoId := 14

def createOne (h : Store) : Option (Nat × Store) := do
  guard (SmSuperSpread.method h classId (key "prototype") protoId)
  let (x,t) ← instantiate h
  guard (SmSuperSpread.method t classId (key "prototype") protoId)
  pure (x,t)

structure Instance (h : Store) (x : Nat) (t : Store) : Prop where
  before : Indexed.read h classId (key "prototype") = some (.object protoId)
  made : Created h x t
  after : Indexed.read t classId (key "prototype") = some (.object protoId)

theorem Instance.links {h x t} (ok : Instance h x t) :
    h.node x = none ∧ t.node x = some {prototype:=some protoId} ∧
    Get deny t classId (key "prototype") (.object classId) t.nodes.length
      (.normal (.object protoId),t) ∧ ∀ j o, h.node j = some o → t.node j = some o := by
  obtain ⟨fresh,receiver,kept⟩ := ok.made.inherited ok.before
  exact ⟨fresh,receiver,Indexed.get_data ok.after deny,kept⟩

theorem createOne_iff {h x t} : createOne h = some (x,t) ↔ Instance h x t := by
  constructor
  · intro ok
    obtain ⟨_,before,a⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,b⟩ := unpack a
    obtain ⟨_,after,done⟩ := unpack b
    cases done
    exact ⟨SmSuperSpread.method_iff.mp (guarded before),instantiate_iff.mp made,
      SmSuperSpread.method_iff.mp (guarded after)⟩
  · intro ok
    exact repack (held (SmSuperSpread.method_iff.mpr ok.before))
      (repack (instantiate_iff.mpr ok.made)
      (repack (held (SmSuperSpread.method_iff.mpr ok.after)) rfl))

def answer (cs : List Closure) (t : Store) (expected : Nat) : Option Unit := do
  let o ← t.node protoId
  let some (.accessor (some f) _ _ _) := o.own (key "answer") | none
  let n ← bodyOf cs f protoId .getter
  guard (HarnessSelf.equal (num n) (num expected))

def Answered (cs : List Closure) (t : Store) (expected : Nat) :=
  ∃ o f s e c n, t.node protoId = some o ∧ o.own (key "answer") = some (.accessor (some f) s e c) ∧
    Found cs f protoId .getter n ∧ num n = num expected

theorem answer_iff {cs t expected} : answer cs t expected = some () ↔ Answered cs t expected := by
  constructor
  · intro ok
    obtain ⟨o,hit,a⟩ := unpack ok
    cases own : o.own (key "answer") with
    | none => rw [own] at a;cases a
    | some d =>
      cases d with
      | data => rw [own] at a;cases a
      | accessor get s e c =>
        cases get with
        | none => rw [own] at a;cases a
        | some f =>
          rw [own] at a
          obtain ⟨n,lookup,test⟩ := unpack a
          exact ⟨o,f,s,e,c,n,hit,own,bodyOf_iff.mp lookup,(HarnessSelf.same_iff _ _).mp (guarded test)⟩
  · rintro ⟨_,_,_,_,_,_,hit,own,lookup,test⟩
    refine repack hit ?_
    rw [own]
    exact repack (bodyOf_iff.mpr lookup) (held ((HarnessSelf.same_iff _ _).mpr test))

theorem Answered.accessed {cs h x t n} (ok : Answered cs t n) (fresh : Instance h x t) :
    Get (getters cs x) t x (key "answer") (.object x) 2 (.normal (num n),t) := by
  obtain ⟨o,f,s,e,c,m,node,own,method,eq⟩ := ok
  have computed := getter (x:=x) (h:=t) method
  rw [eq] at computed
  refine ⟨_,.parent fresh.links.2.1 rfl rfl (.own node own),?_⟩
  rw [← computed]
  exact .getter

end JsProof.Test262.SmClassConstruct
