import Test262MemberIdentifierRun

/-!
Both the stored slot and the independent bracket read are checked.
Their receiver and key agree regardless of the source escape notation.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.MemberIdentifier
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ObjectBox (World State put)
open Objects.Compound.Property (Expression)

def Observed (h : World) (id : ObjectId) (name : Text) : Option Query → Prop
  | none => True
  | some q => q.property = name ∧
    ∃ after, Get calls h id (.string q.property) (.object id) h.nodes.length (.normal q.expected,after)

def Frame.Passed (f : Frame) (strict : Bool) (t : World) : Prop :=
  Objects.Assignment.Executes (f.actions strict) f.heap (.normal f.rhs,t) ∧
  ∃ name o, f.index f.heap = some (.normal (.primitive (.text name)),f.heap) ∧
    t.node f.id = some o ∧ o.own (.string name) = some (.fresh f.rhs) ∧
    Observed t f.id name f.query

variable {h t : World} {strict : Bool} {f : Frame} {id : ObjectId} {name : Text}

theorem observed_iff {query : Option Query} :
    observe h id name query = some () ↔ Observed h id name query := by
  cases query with
  | none => exact ⟨fun _ => True.intro,fun _ => rfl⟩
  | some q =>
    rw [observe,Observed]
    constructor
    · intro ok
      obtain ⟨_,same,next⟩ := unpack ok
      obtain ⟨⟨out,u⟩,got,checked⟩ := unpack next
      cases out with
      | normal v =>
        rw [of_decide_eq_true (guarded checked)] at got
        exact ⟨of_decide_eq_true (guarded same),u,get_iff.mpr got⟩
      | _ => cases checked
    · rintro ⟨same,after,read⟩
      exact repack (CompoundAccess.require_eq same)
        (repack (get_iff.mp read) (CompoundAccess.require_eq rfl))

theorem actual_value {o : Object} {v : V} {q : Query}
    (hit : t.node id = some o) (slot : o.own (.string name) = some (.fresh v))
    (seen : Observed t id name (some q)) :
    q.property = name ∧ q.expected = v := by
  obtain ⟨same,after,read⟩ := seen
  rw [same] at read
  have direct : Get calls t id (.string name) (.object id) 1 (.normal v,t) :=
    ⟨_,.own hit slot,.data⟩
  exact ⟨same,Objects.Completion.normal.inj (congrArg Prod.fst (read.deterministic direct))⟩

theorem selection :
    f.selected = some name ↔ f.index f.heap = some (.normal (.primitive (.text name)),f.heap) := by
  unfold Frame.selected
  constructor
  · intro ok
    obtain ⟨⟨out,w⟩,index,ok⟩ := unpack ok
    cases out <;> try cases ok
    rename_i v
    cases v <;> try cases ok
    rename_i d
    cases d <;> cases ok
    unfold Frame.index at index
    cases path : f.path with
    | dot =>
      rw [path] at index
      cases index
      unfold Frame.index; rw [path]; rfl
    | computed =>
      rw [path] at index
      obtain ⟨v,found,done⟩ := unpack index
      cases v <;> try cases done
      rename_i d
      cases d <;> cases done
      unfold Frame.index; rw [path]
      exact repack found rfl
  · intro found
    exact repack found rfl

theorem base_receiver {receiver : V} (base : f.base h = some (.normal receiver,t)) :
    receiver = .object f.id ∧ t = h ∧ ObjectBox.lookup h f.name = some receiver := by
  unfold Frame.base at base
  obtain ⟨_,_,base⟩ := unpack base
  obtain ⟨_,found,base⟩ := unpack base
  obtain ⟨_,valid,done⟩ := unpack base
  cases done
  exact ⟨of_decide_eq_true (guarded valid),rfl,found⟩

theorem frame_iff : f.run strict = some t ↔ f.Passed strict t := by
  unfold Frame.run
  constructor
  · intro ok
    obtain ⟨⟨status,h⟩,ran,ok⟩ := unpack ok
    cases status with
    | normal v =>
      obtain ⟨_,eq,ok⟩ := unpack ok
      rw [of_decide_eq_true (guarded eq)] at ran
      obtain ⟨_,selected,ok⟩ := unpack ok
      obtain ⟨_,hit,ok⟩ := unpack ok
      obtain ⟨_,slot,ok⟩ := unpack ok
      obtain ⟨token,seen,done⟩ := unpack ok
      cases token; cases done
      exact ⟨Objects.Assignment.run_iff.mp ran,_,_,selection.mp selected,hit,
        of_decide_eq_true (guarded slot),observed_iff.mp seen⟩
    | _ => cases ok
  · rintro ⟨ran,_,_,selected,hit,slot,seen⟩
    exact repack (Objects.Assignment.run_iff.mpr ran)
      (repack (CompoundAccess.require_eq rfl) (repack (selection.mpr selected)
        (repack hit (repack (CompoundAccess.require_eq slot) (repack (observed_iff.mpr seen) rfl)))))

theorem Frame.Passed.written (ok : f.Passed strict t) :
    ∃ k o, ObjectBox.lookup f.heap f.name = some (.object f.id) ∧
      f.index f.heap = some (.normal (.primitive (.text k)),f.heap) ∧
      Objects.Compound.Property.Written CompoundAccess.plain strict f.heap
        (.object f.id,.string k) f.rhs (.normal (),t) ∧
      t.node f.id = some o ∧ o.own (.string k) = some (.fresh f.rhs) ∧
      Observed t f.id k f.query := by
  obtain ⟨ran,k,o,index,hit,slot,seen⟩ := ok
  obtain ⟨b,x,raw,y,w,base,got,rhs,set⟩ :=
    Objects.Assignment.Property.success.mp ran
  obtain ⟨rfl,rfl,lookup⟩ := base_receiver base
  rw [index] at got
  cases got; cases rhs
  obtain ⟨result,actual,done⟩ : ∃ result,
      Objects.Set calls f.heap f.id (.string k) f.rhs (.object f.id)
        f.heap.nodes.length result ∧ Objects.Compound.setResult strict result = (.normal (),t) := by
    cases set with
    | normal box later =>
      cases box
      cases later with
      | normal key atWrite => cases key; exact atWrite
  exact ⟨k,o,lookup,index,.normal rfl ⟨result,actual,done⟩,hit,slot,seen⟩
end JsProof.Test262.MemberIdentifier
