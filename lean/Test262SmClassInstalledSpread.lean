import Test262SmClassInstalledEffects
import Test262SmClassInstalledYield

/-!
Allocate the spread array before evaluating new a(). The inherited symbol selects the iterator method, the function prototype links a fresh generator, and three resumes allocate independent iterator results.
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

def Code.values (code : Code) := [code.first,code.second]
theorem ready : Suspended .suspendedStart := ⟨(fun bad => nomatch bad),(fun bad => nomatch bad)⟩

def openIterator (h : Store) (c x : Nat) : Option (Nat × Store) := do
  guard (SmSuperSpread.method h x SmSuperSpread.symbol (c+8))
  let () ← verify h (c+8) "prototype" (.object (c+7))
  let (g,t) := h.allocate {prototype:=some (c+7)}
  let () ← verify t g "next" (.object 10)
  pure (g,t)

def Opened (h : Store) (c x g : Nat) (t : Store) :=
  Indexed.read h x SmSuperSpread.symbol = some (.object (c+8)) ∧
  Indexed.read h (c+8) (key "prototype") = some (.object (c+7)) ∧
  h.allocate {prototype:=some (c+7)} = (g,t) ∧
  Indexed.read t g (key "next") = some (.object 10)

theorem open_iff {h c x g t} :
    openIterator h c x = some (g,t) ↔ Opened h c x g t := by
  constructor
  · intro ok
    obtain ⟨_,sym,ok⟩ := unpack ok
    obtain ⟨⟨⟩,prot,ok⟩ := unpack ok
    obtain ⟨⟨⟩,found,done⟩ := unpack ok
    cases done
    exact ⟨SmSuperSpread.method_iff.mp (guarded sym),verify_iff.mp prot,rfl,verify_iff.mp found⟩
  · rintro ⟨sym,prot,alloc,found⟩
    cases alloc
    exact repack (held (SmSuperSpread.method_iff.mpr sym)) (repack (verify_iff.mpr prot)
      (repack (verify_iff.mpr found) rfl))

theorem Opened.inherits {h c x g t} (opened : Opened h c x g t) :
    Get deny h x SmSuperSpread.symbol (.object x) h.nodes.length (.normal (.object (c+8)),h) ∧
    (∀ box global, ArrayCallback.bindThis box global true h (.object x) = some (.object x,h)) ∧
    h.node g = none ∧ t.node g = some {prototype:=some (c+7)} ∧
    Get deny t g (key "next") (.object g) t.nodes.length (.normal (.object 10),t) := by
  obtain ⟨sym,_,alloc,found⟩ := opened
  cases alloc
  exact ⟨Indexed.get_data sym _,fun _ _ => rfl,h.allocate_fresh {prototype:=some (c+7)},h.node_allocate {prototype:=some (c+7)},
    Indexed.get_data found _⟩

def collect (code : Code) (c : Nat) (h : Store) : Option (Nat × Store) := do
  let (a,s) ← SmSuperSpread.array h []
  let (x,t) ← construct code s c
  let (g,w) ← openIterator t c x
  let z ← spread g a 0 w .suspendedStart code.values
  pure (a,z)

def Collected (code : Code) (c : Nat) (h : Store) (a : Nat) (z : Store) :=
  ∃ s x t g w, SmSuperSpread.Allocated h [] a s ∧ Constructed code s c x t ∧
    Opened t c x g w ∧ Spread g a 0 w .suspendedStart code.values z

theorem collect_iff {code c h a z} :
    collect code c h = some (a,z) ↔ Collected code c h a z := by
  constructor
  · intro ok
    obtain ⟨⟨_,_⟩,array,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,made,ok⟩ := unpack ok
    obtain ⟨⟨_,_⟩,enter,ok⟩ := unpack ok
    obtain ⟨_,out,done⟩ := unpack ok
    cases done
    exact ⟨_,_,_,_,_,SmSuperSpread.array_iff.mp array,construct_iff.mp made,
      open_iff.mp enter,performed ready out⟩
  · rintro ⟨_,_,_,_,_,array,made,enter,out⟩
    exact repack (SmSuperSpread.array_iff.mpr array) (repack (construct_iff.mpr made)
      (repack (open_iff.mpr enter) (repack (out.replay ready) rfl)))

theorem Collected.completed {code c h a z} (ok : Collected code c h a z) :
    ∃ r, ∃ u v w j : Store,
      Arrays.Inserted u a 0 (.primitive (.text code.first)) v ∧
      Arrays.Inserted w a 1 (.primitive (.text code.second)) j ∧
      ∃ d, Generator.Resumed (steps r) ⟨j,.suspendedYield,[]⟩ () (.object r)
        (.normal d,⟨z,.completed,[]⟩) := by
  obtain ⟨_,_,_,r,_,_,_,_,go⟩ := ok
  obtain ⟨_,_,_,_,one,tail⟩ := Spread.writes go
  obtain ⟨_,_,_,_,two,rest⟩ := Spread.writes tail
  cases rest with
  | stop resume _ _ => exact ⟨r,_,_,_,_,one,two,_,resume⟩

end JsProof.Test262.SmClassInstalled
