import Test262SpeciesEditMethods

/-! On success, recover the actual constructor request, ordered index
operations and final heap. A revoked receiver is rejected at the length
read for slice and splice and at IsArray for concat. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.SpeciesEdits
open Objects

variable {ops : ArraySpecies.Ops State} {h t u : Realm} {id : ObjectId} {m : ArrayEdit.Method}
  {xs : List V} {v : V}

def Prepared (ops : ArraySpecies.Ops State) (h : Realm) (id : Nat)
    (m : ArrayEdit.Method) (xs : List V) (p : ArrayEdit.Plan) (start : Realm) : Prop :=
  let req : ArrayEdit.Request := ⟨m,.object id,xs⟩
  ∃ n x y afterSize afterFirst afterSecond,
    ArrayEdit.measure (edit ops) h id = some (.normal n,afterSize) ∧
    convert afterSize req.start = some (.normal x,afterFirst) ∧
    ArrayEdit.remaining (edit ops) afterFirst req = some (.normal y,afterSecond) ∧
    ArraySpecies.Creates ops afterSecond id p.count (.normal p.target,start) ∧
    p = req.plan id p.target (ArraySearch.toLength n) x y ∧
    p.finalLength ≤ ArraySearch.limit

theorem prepared {p : ArrayEdit.Plan}
    (ok : ArrayEdit.prepare (edit ops) h ⟨m,.object id,xs⟩ = some (.normal p,t)) :
    Prepared ops h id m xs p t := by
  obtain ⟨i,j,n,x,y,a,b,c,d,box,size,first,second,made,plan,bound⟩ := ArrayEdit.prepared ok
  cases box
  cases plan
  exact ⟨n,x,y,b,c,d,size,first,second,creates.mp made,rfl,bound⟩

theorem cut_result (ok : Executes ops h id xs (.cut m) (.normal v,t)) :
    ∃ p start, Prepared ops h id m xs p start ∧
      ArrayEdit.Steps (edit ops) start p.script ⟨.normal (),t,p.script⟩ ∧
      v = .object p.target ∧ p.script.length ≤ SpeciesScripts.budget := by
  obtain ⟨work,ran,small⟩ := ok
  obtain ⟨p,start,plan,result,steps,bound⟩ := ArrayUpdate.success ran
  cases p with
  | cut p =>
    exact ⟨p,start,prepared (ArrayUpdate.cut_setup.mp plan),steps,result,
      Nat.le_trans (Nat.le_of_eq bound) small⟩
  | ends =>
    obtain ⟨⟨reply,u⟩,_,eq⟩ := Assign.map_some plan
    cases reply <;> cases eq

theorem cut_revoked (off : SpeciesScripts.resolve h id = some none)
    (m : ArrayEdit.Method) (xs : List V) (ops : ArraySpecies.Ops State) :
    invoke ops h id xs (.cut m) = some (.typeError,h) := by
  have fault : ArrayEdit.measure (edit ops) h id = some (.typeError,h) := by
    rw [ArrayEdit.measure]
    change (SpeciesScripts.get h id Assign.lengthKey).bind _ = _
    rw [(SpeciesScripts.no_trap off _).1]
    rfl
  have abort : ArrayEdit.prepare (edit ops) h ⟨m,.object id,xs⟩ = some (.typeError,h) := by
    rw [ArrayEdit.prepare]
    dsimp only [ArraySearch.toObject,Option.bind,Outcome.bind]
    rw [fault]
  apply invoke_iff.mpr
  refine ⟨0,ArrayUpdate.Executes.typeError ?_,Nat.zero_le _⟩
  rw [ArrayUpdate.prepare]
  dsimp only
  rw [abort]
  rfl

theorem concat_revoked (off : SpeciesScripts.resolve h id = some none) (xs : List V) :
    invoke SpeciesScripts.species h id xs .concat = some (.typeError,h) := by
  have bad : (edit SpeciesScripts.species).allocate h id 0 = some (.typeError,h) := by
    change ArraySpecies.create SpeciesScripts.species h id 0 = _
    rw [ArraySpecies.create]
    change (SpeciesScripts.isArray h id).bind _ = _
    rw [(SpeciesScripts.no_trap off Assign.lengthKey).2.1]
    rfl
  apply invoke_iff.mpr
  refine ⟨0,ArrayConcat.Executes.typeError ?_,Nat.zero_le _⟩
  rw [ArrayConcat.beginCall]
  dsimp only [ArraySearch.toObject,Option.bind,Outcome.bind]
  change ((edit SpeciesScripts.species).allocate h id 0).map _ = _
  rw [bad]
  rfl

theorem copy_locked {o : Object} {d : Descriptor} {i j k : Nat}
    (found : ArrayEdit.probe (edit ops) h i k = some (.normal (some v),t))
    (node : t.node id = some o) (slot : o.own (Assign.indexKey j) = some d)
    (deny : d.configurable = false) :
    ArrayEdit.Action.perform (edit ops) h (.copy i id k j) = some (.typeError,t) :=
  (ArrayEdit.copy_value found).trans (SpeciesScripts.locked node slot deny v)

theorem copy_closed {o : Object} {i j k : Nat}
    (found : ArrayEdit.probe (edit ops) h i k = some (.normal (some v),t))
    (node : t.node id = some o) (slot : o.own (Assign.indexKey j) = none)
    (deny : o.extensible = false) :
    ArrayEdit.Action.perform (edit ops) h (.copy i id k j) = some (.typeError,t) :=
  (ArrayEdit.copy_value found).trans (SpeciesScripts.nonextensible node slot deny v)

end JsProof.Test262.SpeciesEdits
