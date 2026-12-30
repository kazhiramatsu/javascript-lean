import Test262SmStrictMethodRead

/-!
ToObject makes a fresh transient String object on each property access. Its identity cannot be written back into the method's this binding. The array reserves an intervening identity before its first element expression.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmStrictMethod
open Objects
open Values (Text)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish textToken)
open GeneratorMeta (ascii unpack guarded)

open GeneratorMeta (V key flag num str repack)
open AsyncFromSync (numberToken booleanToken)


open SmStrictReceiver (Store calls initial proto)
open Objects.Iteration

open SmStrictPut (same assignment props realm)
open SmStrictReceiver (Frame recv)



def valid (s : Text) := decide (s.length ≤ 4294967295) && s.all (fun u => u < 65536)

def lookup (h : Store) (s : Text) : Option Store := do
  guard (valid s)
  let (.normal (_,v),t) ← Compound.Property.read props h (string s,str "m") | none
  guard (decide (v = method))
  pure t

structure Lookup (h : Store) (s : Text) (t : Store) : Prop where
  read : Compound.Property.Read props h (string s,str "m")
    (.normal ((string s,key "m"),method),t)
  box : ∃ o i, Assign.wrapper proto (string s) = some o ∧ Boxing.New h o i t ∧
    Get calls t i (key "m") (string s) t.nodes.length (.normal method,t)

theorem looked {h s t} (ok : lookup h s = some t) : Lookup h s t := by
  obtain ⟨_,small,ok⟩ := unpack ok
  obtain ⟨⟨c,z⟩,r,ok⟩ := unpack ok
  obtain ⟨len,units⟩ := Bool.and_eq_true_iff.mp (guarded small)
  have valid : Boxing.Boxable (string s) := ⟨of_decide_eq_true len,units⟩
  obtain ⟨o,i,u,w,done,fresh,_⟩ := Boxing.wrapped realm h valid (mode:=.valueOf) trivial
  have base : Lineage.coerce props.realm h (string s) = some (.normal i,u) := by
    change Lineage.coerce realm _ _ = _
    rw [Lineage.coerce,done]
    rfl
  cases c with
  | normal pair =>
    obtain ⟨loc,v⟩ := pair
    obtain ⟨_,test,ok⟩ := unpack ok
    cases ok
    have eq : v = method := of_decide_eq_true (guarded test)
    rw [eq] at r
    have read := Compound.Property.read_iff.mp r
    cases read with
    | normal a b =>
      cases Option.some.inj (base.symm.trans a)
      cases b with
      | normal e g =>
        have e' : some (Objects.Completion.normal (key "m"),u) = _ := e
        cases Option.some.inj e'
        cases g with
        | normal hit answer =>
          cases answer
          have got := get_iff.mpr hit
          obtain ⟨d,search,read⟩ := got
          cases SmStrictReceiver.fixed read
          exact ⟨.normal base (.normal rfl (.normal hit rfl)),o,i,w,fresh,d,search,read⟩
  | _ => cases ok

abbrev factory : Arrays.Factory Unit := ⟨some 25,fun _ _ => ()⟩

theorem distinct {h s t u} (a : Lookup h s t) (b : Lookup (factory.reserve t) s u) :
    ∃ i j o, Boxing.New h o i t ∧ Boxing.New (factory.reserve t) o j u ∧ i ≠ j := by
  obtain ⟨o,i,left,one,_⟩ := a.box
  obtain ⟨other,j,right,two,_⟩ := b.box
  cases Option.some.inj (left.symm.trans right)
  refine ⟨_,_,_,one,two,?_⟩
  intro eq
  have kept : (factory.reserve t).node i = some o := Heap.allocate_preserves one.shape factory.blank
  rw [eq,two.fresh] at kept
  cases kept

end JsProof.Test262.SmStrictMethod
