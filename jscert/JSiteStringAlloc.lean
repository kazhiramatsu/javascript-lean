import JSiteStringSeed

/-! The unconstrained property persists through both allocation and the
mandatory "length" update. All seven premises are witnessed independently. -/
namespace JsProof.JSCert.Typed.NoSymbols.StringBox
open Concrete Objects Total Invariant
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option backward.match.sparseCases false
set_option Elab.async false

def payload : E .t_value := F.JsNumber_of_int_1 (F.String_length_1 F.lit1)
def length : E .t_attributes := F.attributes_data_intro_constant_1 payload

theorem length_eq : length.val = .attr size := by
  have zero : (F.String_length_1 F.lit1).val = .z 0 :=
    compute_eq (xs:=[units []]) (k:="String.length") r72 (by simp [T.ok,units]) rfl
  have value : payload.val = num (.ofInt 0) := Site.numberValue _ 0 zero
  have part : (F.attributes_data_intro_constant_1 payload).val = .attr size := by
    change op {} "attributes_data_intro_constant" [payload.val] = _
    rw [value]
    exact compute_eq r99 (by simp [T.ok,num]) rfl
  change op {} "attributes_data_of" [(F.attributes_data_intro_constant_1 payload).val] = _
  rw [part]
  exact compute_eq r100 (by simp [T.ok]) rfl

def box (i : Int) : E .t_object_loc := ⟨loc (i.toNat+65536),.objectId _⟩
def frame (o e : T) (i : Int) := T.node "state" [o,e,.z i]
def inserted (o e : T) (i : Int) := frame (putKey o (box i).val bad.val) e (i+1)
def image (o e : T) (i : Int) := store (inserted o e i) (box i).val written.val

theorem insert_ok {o e i} (ok : (frame o e i).ok = true) :
    (inserted o e i).ok = true := by
  apply storeOK (s:=frame o e (i+1)) (l:=(box i).val) (o:=bad.val)
  · simpa only [frame,T.ok,List.all_cons] using ok
  · simp [box,loc,T.ok]
  · exact badClean
  · change 0 < 3; decide

theorem image_ok {o e i} (ok : (frame o e i).ok = true) : (image o e i).ok = true :=
  storeOK (insert_ok ok) (by simp [box,loc,T.ok]) (at_ok installed) (by change 0 < 3; decide)

theorem read_after (o e : T) (i : Int) (entry : T) :
    getObj (frame (putKey o (box i).val entry) e (i+1)) (box i).val = entry := by
  change (((pair (box i).val entry :: (removeKey o (box i).val).args).find?
    (fun p => p.atN 0 == (box i).val)).map (fun p => p.atN 1)).getD (.fault "dangling") = _
  have yes : ((pair (box i).val entry).atN 0 == (box i).val) = true := (T.beq_iff _ _).mpr rfl
  rw [List.find?_cons,yes]
  rfl

theorem exposed {s l : T} (eq : getObj s l = written.val) : ¬ Free s :=
  fun h => forbidden (show Free written.val from by rw [← eq]; exact h.getObj l)

theorem image_dirty (o e : T) (i : Int) : ¬ Free (image o e i) :=
  exposed (s:=image o e i) (l:=(box i).val)
    (read_after (putKey o (box i).val bad.val) e i written.val)

variable {s : State} {o e : T} {i : Int}

theorem allocation (ok : s.val.ok = true) (eq : s.val = frame o e i) :
    (F.object_alloc_2 s bad).val = pair (box i).val (inserted o e i) := by
  exact compute_eq (k:="object_alloc") (xs:=[s.val,bad.val]) r323
    (by simp [ok,badClean]) (by rw [eq]; rfl)

def initialWrite (ok : s.val.ok = true) (eq : s.val = frame o e i) : State :=
  ⟨inserted o e i, .second (by
    have h := (F.object_alloc_2 s bad).property
    rw [allocation ok eq] at h
    exact h)⟩

theorem sixth (ok : s.val.ok = true) (eq : s.val = frame o e i) :
    F.sym42 (box i) (initialWrite ok eq) = F.object_alloc_2 s bad := by
  apply Subtype.ext
  rw [allocation ok eq]
  have safe := insert_ok (show (frame o e i).ok = true from eq ▸ ok)
  exact node_eq (k:=",") (xs:=[(box i).val,inserted o e i]) r42
    (by simp [safe,box,loc,T.ok])

def completed (ok : s.val.ok = true) (eq : s.val = frame o e i) :=
  F.object_write_3 (initialWrite ok eq) (box i) written

theorem completed_eq (ok : s.val.ok = true) (eq : s.val = frame o e i) :
    (completed ok eq).val = image o e i := by
  have safe := insert_ok (show (frame o e i).ok = true from eq ▸ ok)
  exact compute_eq (k:="object_write") (xs:=[inserted o e i,(box i).val,atObject installed])
    r373 (by simp only [List.all_cons,List.all_nil,safe,at_ok]; simp [box,T.ok,loc]) rfl

theorem seventh (ok : s.val.ok = true) (eq : s.val = frame o e i) :
    holds (F.object_set_property_5 (initialWrite ok eq) (box i) F.lit27 length (completed ok eq)) := by
  change op {} "object_set_property"
    [inserted o e i,(box i).val,units [108,101,110,103,116,104],length.val,(completed ok eq).val] = yes
  rw [length_eq,completed_eq]
  have before : (frame o e i).ok = true := eq ▸ ok
  have safe : (box i).val.ok = true := by simp [box,T.ok,loc]
  apply (Arguments.accepts r364 (b:=written.val.ok && image o e i == image o e i) ?_).mpr
  · exact ⟨by simp only [List.all_cons,List.all_nil,insert_ok before,image_ok before,safe];
               simp [units,T.ok],by rw [show written.val.ok = true from at_ok installed,
                 (T.beq_iff _ _).mpr rfl]; rfl⟩
  · let changeProp := fun a : Object => a.put (.string [108,101,110,103,116,104]) size
    change some (flag ((modify (getObj (inserted o e i) (box i).val) changeProp).ok &&
      store (inserted o e i) (box i).val (modify (getObj (inserted o e i) (box i).val) changeProp) == image o e i)) = _
    rw [show getObj (inserted o e i) (box i).val = bad.val from read_after _ _ _ _]
    rfl

end JsProof.JSCert.Typed.NoSymbols.StringBox
