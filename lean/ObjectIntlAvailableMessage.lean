import ObjectIntlAvailableSearch
import ObjectArrayJoin

/-!
An assertion message evaluates supported.join(", ") eagerly, even
when the assertion succeeds. At length one the array reads the
element, converts a primitive string and appends only that element.
No locale-specific formatting or separator insertion is involved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Availability
open Values (Text)
open Locales (text)
open Filter (State Memory)
open ArrayCallback.Dense (base)

def separator := Options.ascii ", "

def joining (call : Calls State) : ArrayJoin.Ops State :=
  ⟨base call,fun h v => match v with
    | .primitive (.text s) => if Strings.allowed s then some (Completion.normal s,h) else none
    | _ => none⟩

theorem joined {h : Memory} {tag : Text} (made : Canonical.Created 5 h [tag])
    (valid : Strings.allowed tag = true) (call : Calls State) :
    ArrayJoin.Executes (joining call) (output h tag) (.object h.nodes.length)
      (text separator) (.normal tag,output h tag) 1 := by
  have length : (joining call).base.get (output h tag) h.nodes.length Assign.lengthKey =
      some (Completion.normal (ArrayCallback.indexValue 1),output h tag) := get_iff.mp (made.length call)
  have size : ArrayJoin.measure (joining call) (output h tag) h.nodes.length =
      some (Completion.normal 1,output h tag) := by
    rw [ArrayJoin.length_read length]
    change some (Completion.normal (ArraySearch.toLength (ArraySearch.truncate (.ofNat 1))),output h tag) = _
    rw [ArraySearch.length_nat (n:=1) (by decide)]
  have start : ArrayJoin.prepare (joining call) (output h tag) (.object h.nodes.length)
      (text separator) = some (Completion.normal ⟨h.nodes.length,1,separator⟩,output h tag) := by
    rw [ArrayJoin.before_separator rfl size]
    rfl
  have slot : (joining call).base.get (output h tag) h.nodes.length (Assign.indexKey 0) =
      some (Completion.normal (text tag),output h tag) := get_iff.mp ((made.indexed 0 (text tag)
        (Nat.zero_lt_succ _) rfl).2 call)
  refine .ready start (.more (Nat.zero_lt_succ _) (ArrayJoin.advance_iff.mpr
    ⟨[],tag,rfl,?_,?_⟩) (.done (Nat.lt_irrefl 1)))
  · rw [ArrayJoin.element_read slot]
    change (if Strings.allowed tag then some (Completion.normal tag,output h tag) else none) = _
    rw [ite_eq_left valid]
  · rw [Strings.allowed,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact ArrayJoin.append_iff.mpr ⟨by rw [List.length_nil,Nat.zero_add];exact valid.2,rfl⟩

end JsProof.Objects.Intl.Availability
