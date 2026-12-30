import Test262SmClassNamesRead
import Test262SmMethodYieldHistory

/-!
Keep each new string binding after += and each committed property. The generator activation runs a separate existing implementation of the two suspensions. Its actual next results and key-dependent writes are retained.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmClassNames
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken booleanToken)
open GeneratorMeta (ascii unpack guarded V key flag num str repack fn hidden link)
open FunctionNew (Store deny)
open Objects.Iteration
open SmClassMembers (held same endCheck dataFn dataFn_iff)
open SmSuperSpread (number cls method method_iff)
open SmClassPrototype (verify verify_iff)

open SmIntrinsicError (Ready Checked next)
open SmMethodLiteral (Slice Command expectation GeneratedCheck)
open SmStrictRebind (less)
open SmMethodLiteral.Generated (name label stem)

namespace Sequence

open Protected (target)
open Access (Entry session Built)

-- Property evaluation returns the new binding after +=. In the third
-- definition the captured key predates evaluation of the value.
inductive Part where
  | value (k : Key) (text : Text)
  | computed (label text : Text)
  | read (piece : String)
  | write (piece : String)

def parts : List Part := [.value (key "a") [97],.read "b",.computed [99] [100],.write "e"]
def next (s : Text) : Part → Text × Key
  | .value k text => (s ++ text,k)
  | .computed a b => ((s ++ a) ++ b,.string (s ++ a))
  | .read x | .write x => (s ++ ascii x,.string (s ++ ascii x))

def act (h : Store) (s : Text) (p : Part) : Option Store :=
  let (v,k) := next s p
  match p with
  | .value .. | .computed .. => SmMethodYield.put h target k (.primitive (.text v))
  | .read _ => Access.put (h.allocate (fn 1 "get ab" 0)).2 target k
    (SmMethodLiteral.Form.getter.request h.nodes.length)
  | .write _ => Access.put (h.allocate (fn 1 "set abcde" 1)).2 target k
    (SmMethodLiteral.Form.setter.request h.nodes.length)

inductive Steps : Store → Text → List Part → Store → Text → Prop
  | done : Steps h text [] h text
  | more : act h s p = some t → Steps t (next s p).1 ps u y → Steps h s (p::ps) u y

def afterA := Protected.empty.setNode target
  (SmMethodYield.holder.put (key "a") (.fresh (str "a")))
def afterB := (act afterA [97] (.read "b")).getD afterA
def afterC := (act afterB [97,98] (.computed [99] [100])).getD afterB
def afterD := (act afterC [97,98,99,100] (.write "e")).getD afterC

def own (k : String) (d : Objects.Descriptor) :=
  (afterD.node target).bind (fun o : Object => o.own (key k)) = some d

theorem ordered : Steps Protected.empty [] parts afterD (ascii "abcde") ∧
    own "a" (.fresh (str "a")) ∧ own "ab" (.accessor (some 9) none true true) ∧
    own "abc" (.fresh (str "abcd")) ∧ own "abcde" (.accessor none (some 10) true true) :=
  ⟨.more (t:=afterA) rfl (.more (t:=afterB) rfl
    (.more (t:=afterC) rfl (.more (t:=afterD) rfl .done))),rfl,rfl,rfl,rfl⟩

end Sequence

namespace Pause
open SmMethodYield (Row Iterated Effects iterate)

-- A declaration carries a prototype whose prototype is the intrinsic
-- generator prototype. No outer object-literal method is synthesized.
def origin := SmClassMembers.start
def proto := (origin.allocate SmMethodYield.instancePrototype).2
def callable := (proto.allocate (SmMethodYield.definition "g" 0 14)).2
def created := (callable.allocate (SmClassConstruct.instanceObject 14)).2

theorem opened :
    origin.node 14 = none ∧ proto.node 14 = some SmMethodYield.instancePrototype ∧
    proto.node 15 = none ∧ callable.node 15 = some (SmMethodYield.definition "g" 0 14) ∧
    Indexed.read callable 15 (key "prototype") = some (.object 14) ∧ callable.node 16 = none ∧
    created.node 16 = some (SmClassConstruct.instanceObject 14) ∧
    Indexed.read created 16 (key "next") = some (.object 10) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def Completed (r : Row) := ∃ t, Iterated r 16 created t ∧
  ∃ a b c u w z, Effects created r a b c u w z ∧ t = z.store

def executed (r : Row) := (iterate r 16 created).isSome

theorem done_iff {r} : executed r = true ↔ Completed r := by
  constructor
  · intro ok
    unfold executed at ok
    cases ran : iterate r 16 created with
    | none => rw [ran] at ok;cases ok
    | some t =>
      have seen := SmMethodYield.iterate_iff.mp ran
      refine ⟨t,seen,?_⟩
      obtain ⟨a,b,c,u,w,z,story,_,_,_,_,_,endState⟩ := seen
      exact ⟨a,b,c,u,w,z,story.effects,endState⟩
  · rintro ⟨_,seen,_⟩
    rw [executed,SmMethodYield.iterate_iff.mpr seen]
    rfl
end Pause

end JsProof.Test262.SmClassNames
