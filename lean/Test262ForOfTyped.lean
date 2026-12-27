import Test262ForOfTypedRead

/-!
The source theorem joins complete parsing, validated allocation,
ordered initialization, four successful live reads, optional writes,
final state, and the exact number of observed comparisons. Nothing
depends on a byte order chosen by an untrusted source translator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForOf.Typed
open JsProof.Objects.DataViews (Bytes)
open JsProof.Objects.TypedArrays (Fixed SetRead)
open ByteConversions (Field)
open TypedArrayConversion (element signature)
open TypedArrayInstances (initial)

/-- Runtime byte contents immediately before allocation are arbitrary.
The live view is freshly allocated and exclusively held. -/
def Realized (p : Program) (r : Final State) : Prop :=
  let a := array p.field p.values.length
  TypedArrayInstances.Created (element p.field) p.values.length initial ∧
  (∀ (little : Bool) (h : Bytes), ∃ ready k,
    Initialization a p.field little 0 p.values h ready ∧
    ByteRun a p.field little p.edit 4 p.start ready r.state k ∧
    Mirrors a p.field little r.state.table k ∧
    r.state.index = a.count ∧ r.state.observations.length = 4 ∧
    a.get p.field.format little r.state.index k = .undef)

theorem realized {p : Program} {r}
    (size : p.values.length = 4) (slots : p.expected.length = 4)
    (ran : p.eval = some r) (ok : p.valid r = true) : Realized p r := by
  obtain ⟨all,edit,⟨n,v,pre,_,_⟩,used,_⟩ := execution ran ok
  refine ⟨allocation _ _,?_⟩
  intro little h
  let a := array p.field p.values.length
  have kind : a.kind = element p.field := rfl
  have room : 0 + p.values.length ≤ a.count := Nat.le_of_eq (Nat.zero_add _)
  obtain ⟨ready,writes⟩ := allocate_bytes kind room all little h
  have start : Mirrors a p.field little p.start.table ready := initialized writes kind rfl
  obtain ⟨k,bytes,last⟩ := simulate pre (Nat.le_of_eq slots) edit start
  have consumed : p.expected.length = r.state.expected.length + n := bytes.consumed
  rw [slots,used,List.length,Nat.zero_add] at consumed
  subst n
  have progress := bytes.count
  have count : r.state.index = a.count := progress.1.trans
    ((Nat.zero_add _).trans size.symm)
  have reports : r.state.observations.length = 4 := progress.2.trans (Nat.zero_add _)
  exact ⟨ready,k,writes,bytes,last,count,reports,
    a.out_of_range (Nat.le_of_eq count.symm) _ little k⟩

theorem checked {strict source} (ok : Pass profile strict source) :
    ∃ ts p r, LexedWith lexAll strict source ts ∧ read ts = some p ∧
      p.eval = some r ∧ Realized p r ∧ r.state.expected = [] ∧
      queue r.state.expected = ⟨none,none,none,none⟩ ∧
      datum r.state.index = datum p.count := by
  obtain ⟨ts,p,r,lexed,parsed,ran,ok⟩ := ok
  obtain ⟨size,slots⟩ := four parsed
  have supported := realized size slots ran ok
  obtain ⟨_,_,_,empty,total⟩ := execution (p := p) ran ok
  exact ⟨ts,p,r,lexed,parsed,ran,supported,empty,by rw [empty]; rfl,total⟩

theorem visible_on_next {a f little xs h k i x}
    (before : Mirrors a f little xs h)
    (write : Writes a f little (i+1) x h k) :
    cell (applyEdit (some ⟨i+1,x⟩) xs) (i+1) = some x ∧
    a.get f.format little (i+1) k = .primitive (datum x) ∧
    a.get f.format little i k = a.get f.format little i h := by
  have index := write.index
  rw [← before.size] at index
  exact ⟨read_change _ index _,write.observed,write.distinct (Nat.succ_ne_self _)⟩

end JsProof.Test262.ForOf.Typed
