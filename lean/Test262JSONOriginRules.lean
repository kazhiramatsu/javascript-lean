import Test262JSONOrigin

/-! A derivation relates each literal to its actual input span and
each member to the particular own data property on its parent. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.JSONOrigin
open Objects JSONSlice
open Values (Text)
open GeneratorMeta (V Store)
open Objects.Assign (bind_some_iff)
open ModuleJSON (acceptedGuard)
open JSONGrammar (trim)

mutual
inductive Recorded (h : Store) : Book → V → Text → Fragment → Prop where
  | primitive (atom : Atom text row rest) (eq : row.value = .primitive d) :
      Recorded h book (.primitive d) text ⟨row,book,rest⟩
  | object (node : h.node i = some o) (first : opening o xs = some (array,rest))
      (body : Group h o array [] book rest members)
      (span : trim xs = raw ++ members.tail) :
      Recorded h book (.object i) xs
        ⟨⟨.object i,raw,members.refs⟩,members.rows,members.tail⟩
inductive Group (h : Store) : Object → Bool → Edges → Book → Text → Members → Prop where
  | close (endOfGroup : lead array refs xs = some (.closed tail)) :
      Group h o array refs book xs ⟨refs,book,tail⟩
  | next (label : lead array refs xs = some (.property name body))
      (slot : o.own (.string name) = some (.fresh v))
      (entry : Recorded h book v body child)
      (rest : Group h o array ((name,child.rows.length) :: refs)
        (child.root :: child.rows) child.tail members) :
      Group h o array refs book xs members
end

variable {h : Store} {book : Book} {v : V} {xs : Text} {f : Fragment}

def Correct (h : Store) (run : Reader) :=
  ∀ {book v xs out}, run book v xs = some out → Recorded h book v xs out

theorem collected {o array run} (ready : Correct h run)
    (budget : Nat) {refs book xs result}
    (ok : collect run o array budget refs book xs = some result) :
    Group h o array refs book xs result := by
  induction budget generalizing refs book xs with
  | zero => cases ok
  | succ n ih =>
    rw [collect] at ok
    obtain ⟨head,first,ok⟩ := bind_some_iff.mp ok
    cases head with
    | closed tail => cases ok; exact .close first
    | property name body =>
      obtain ⟨item,slot,ok⟩ := bind_some_iff.mp ok
      obtain ⟨child,entry,ok⟩ := bind_some_iff.mp ok
      exact .next first (fresh_slot slot) (ready entry) (ih ok)

theorem scanned (h : Store) (depth : Nat) : Correct h (scan h depth) := by
  induction depth with
  | zero => intro book v xs out no; cases no
  | succ n ih =>
    intro book v xs out ok
    rw [scan] at ok
    unfold step at ok
    cases v with
    | symbol => cases ok
    | primitive d =>
      obtain ⟨⟨row,rest⟩,atom,ok⟩ := bind_some_iff.mp ok
      obtain ⟨_,same,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .primitive (consumed atom) (of_decide_eq_true (acceptedGuard same))
    | object i =>
      obtain ⟨o,node,ok⟩ := bind_some_iff.mp ok
      obtain ⟨⟨array,rest⟩,openToken,ok⟩ := bind_some_iff.mp ok
      obtain ⟨members,contents,ok⟩ := bind_some_iff.mp ok
      obtain ⟨raw,span,ok⟩ := bind_some_iff.mp ok
      cases ok
      exact .object node openToken (collected (run:=scan h n) ih _ contents) (exact_cut span)

def Captured (h : Store) (v : V) (xs : Text) (f : Fragment) :=
  Recorded h [] v xs f ∧ trim f.tail = []

theorem captured (ok : capture h v xs = some f) : Captured h v xs f := by
  unfold capture at ok
  obtain ⟨_,read,ok⟩ := bind_some_iff.mp ok
  obtain ⟨_,finished,ok⟩ := bind_some_iff.mp ok
  cases ok
  exact ⟨scanned h _ read,of_decide_eq_true (acceptedGuard finished)⟩

theorem Recorded.span (matched : Recorded h book v xs f) :
    f.root.value = v ∧ trim xs = f.root.source ++ f.tail := by
  cases matched with
  | primitive atom eq => cases atom with | consumed _ _ text => exact ⟨eq,text⟩
  | object _ _ _ slice => exact ⟨rfl,slice⟩

end JsProof.Test262.JSONOrigin
