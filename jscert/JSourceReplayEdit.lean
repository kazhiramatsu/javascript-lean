import JSourceReplayStore

/-! The exact, unique post-state for each concrete storage primitive.
These are equivalences of *storage guards*. JavaScript permissions
are separate from the operations on the underlying property table. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete Typed Objects Values
open Typed.Total Typed.Total.Heap


variable {s t : E .t_state} {l : E .t_object_loc} {o : Object} {c m : T}
  {name : Text} {d : Descriptor}

def HeapReplay.key (valid : Text.Valid name) : E .t_string :=
  ⟨units name,.utf16 name valid⟩

theorem HeapReplay.holds_iff {k : String} {xs : List T} {v : Bool}
    (rt : route k xs.length = some (k,xs.length,"compute"))
    (ev : compute {} k xs = some (flag v)) :
    op {} k xs = yes ↔ xs.all T.ok = true ∧ v = true := by
  unfold route at rt
  cases ok : xs.all T.ok with
  | false => simp [op,ok,yes,flag]
  | true =>
    rw [show op {} k xs = flag v by simp [op,ok,rt,ev]]
    cases v <;> simp [flag,yes]

theorem HeapReplay.decisive {k : String} {xs : List T} {r : E .t_state}
    (ok : r.val.ok = true) (args : xs.all T.ok = t.val.ok)
    (rt : route k xs.length = some (k,xs.length,"compute"))
    (ev : compute {} k xs = some (flag (r.val == t.val))) :
    op {} k xs = yes ↔ t = r := by
  rw [HeapReplay.holds_iff rt ev,args,T.beq_iff]
  exact ⟨fun h => Subtype.ext h.2.symm,fun h => h.symm ▸ ⟨ok,rfl⟩⟩

theorem HeapReplay.Ready.set_iff (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) (d : Descriptor) (t : E .t_state) :
    holds (F.object_set_property_5 s l (HeapReplay.key valid) (HeapReplay.attribute d) t) ↔
    t = r.put valid d := by
  change op {} "object_set_property" [s.val,l.val,units name,.attr d,t.val] = yes ↔ _
  apply HeapReplay.decisive (r.afterPut valid d).state _ r364
  · have step (x y : T) : compute {} "object_set_property" [x,y,units name,.attr d,t.val] =
        let b := modify (getObj x y) (fun obj => obj.put (.string name) d)
        some (flag (b.ok && store x y b == t.val)) := by rfl
    rw [step,r.found]
    change some (flag ((record (o.put (.string name) d) c m).ok &&
      (r.put valid d).val == t.val)) = _
    rw [r.ok,Bool.true_and]
  · simp [r.state,r.pointer,units,T.ok]

theorem HeapReplay.Ready.remove_iff (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) (t : E .t_state) :
    holds (F.object_rem_property_4 s l (HeapReplay.key valid) t) ↔
    t = r.erase valid := by
  change op {} "object_rem_property" [s.val,l.val,units name,t.val] = yes ↔ _
  apply HeapReplay.decisive (r.afterErase valid).state _ r360
  · have step (x y : T) : compute {} "object_rem_property" [x,y,units name,t.val] =
        let b := modify (getObj x y) (fun obj => obj.erase (.string name))
        some (flag (b.ok && store x y b == t.val)) := by rfl
    rw [step,r.found]
    change some (flag ((record (o.erase (.string name)) c m).ok &&
      (r.erase valid).val == t.val)) = _
    rw [r.ok,Bool.true_and]
  · simp [r.state,r.pointer,units,T.ok]

def HeapReplay.option : Option Descriptor → E (.opt .t_attributes)
  | none => F.None_0
  | some d => F.Some_1 (HeapReplay.attribute d)

theorem HeapReplay.option_val (x : Option Descriptor) :
    (HeapReplay.option x).val = opt T.attr x := by
  cases x with
  | none => rfl
  | some desc =>
    change op {} "Some" [.attr desc] = _
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl

theorem HeapReplay.option_inj (x y : Option Descriptor) :
    opt T.attr x = opt T.attr y ↔ x = y := by
  cases x <;> cases y <;> simp [opt,present,absent,atom]

set_option backward.match.sparseCases true in
theorem HeapReplay.Ready.property_iff (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) (expected : Option Descriptor) :
    holds (F.object_property_4 s l (HeapReplay.key valid) (HeapReplay.option expected)) ↔
    o.own (.string name) = expected := by
  change op {} "object_property" [s.val,l.val,units name,(HeapReplay.option expected).val] = yes ↔ _
  rw [HeapReplay.option_val]
  have clean : (opt T.attr expected).ok = true := by
    cases expected <;> simp [opt,present,absent,atom,T.ok]
  have step : compute {} "object_property" [s.val,l.val,units name,opt T.attr expected] =
      some (flag (opt T.attr (o.own (.string name)) == opt T.attr expected)) := by
    have byKey (x y z : T) : heapOps "object_property" [x,y,units name,z] =
        match (getObj x y).atN 0 with
        | .obj obj => some (flag (opt T.attr (obj.own (.string name)) == z))
        | _ => some no := by rfl
    rw [compute,byKey,r.found]
    rfl
  rw [HeapReplay.holds_iff r356 step,T.beq_iff,HeapReplay.option_inj]
  exact and_iff_right (by simp only [List.all_cons,List.all_nil,r.state,r.pointer,clean,
    show (units name).ok = true by simp [units,T.ok],Bool.true_and])

theorem HeapReplay.Ready.put_read (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) (d : Descriptor) :
    holds (F.object_property_4 (r.put valid d) l (HeapReplay.key valid)
      (F.Some_1 (HeapReplay.attribute d))) :=
  ((r.afterPut valid d).property_iff valid (some d)).mpr (o.own_put _ _)

theorem HeapReplay.Ready.erase_read (r : HeapReplay.Ready s l o c m)
    (valid : Text.Valid name) :
    holds (F.object_property_4 (r.erase valid) l (HeapReplay.key valid) F.None_0) :=
  ((r.afterErase valid).property_iff valid none).mpr (o.own_erase _)


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.HeapReplay.holds_iff
#print axioms JsProof.JSCert.Source.HeapReplay.decisive
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.set_iff
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.remove_iff
#print axioms JsProof.JSCert.Source.HeapReplay.option_val
#print axioms JsProof.JSCert.Source.HeapReplay.option_inj
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.property_iff
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.put_read
#print axioms JsProof.JSCert.Source.HeapReplay.Ready.erase_read
