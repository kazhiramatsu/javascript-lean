import JTChecks
import JRoute0
import JRoute1
import JRoute2
import JRoute3
import JRoute4
import JRoute5

/-! Forward erasure into the concrete raw relation. Bindings are checked
against the legacy model, whose sort tests differ from the typed Has
judgment. Only parse can read the parser's input table. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 13000
set_option Elab.async false

namespace JsProof.JSCert.Erasure
open Concrete Typed

/-- Reuse the kernel-checked dispatch rows. No reduction of the
entire catalog is needed when proving a specific operation's result. -/
theorem routedCompute (cfg : Input) (xs : List T) {k : String}
    (r : Total.route k xs.length = some (k,xs.length,"compute"))
    (h : xs.all T.ok = true) :
    op cfg k xs = (compute cfg k xs).getD (.fault k) := by
  unfold Total.route at r
  simp only [op,h,r]
  rfl

theorem routedAtom (cfg : Input) {k : String}
    (r : Total.route k 0 = some (k,0,"node")) : op cfg k [] = atom k := by
  unfold Total.route at r
  simp only [op,List.all_nil,List.length_nil,r]
  rfl

theorem syntax_closed (cfg : Input) (k : String) (xs : List T) (h : k ≠ "parse") :
    syntaxOps cfg k xs = syntaxOps {} k xs := by
  rw [syntaxOps.eq_def,syntaxOps.eq_def (cfg := {})]
  split <;> first | rfl | contradiction

theorem compute_closed (cfg : Input) (k : String) (xs : List T) (h : k ≠ "parse") :
    compute cfg k xs = compute {} k xs := by
  unfold compute
  rw [syntax_closed cfg k xs h]

theorem except_parse (cfg : Input) (k : String) (xs : List T) (h : k ≠ "parse") :
    (model cfg).op k xs = op {} k xs := by
  change op cfg k xs = op {} k xs
  simp only [op,compute_closed cfg k xs h]

/- Working with keyed operations keeps kernel conversion from evaluating
the entire dynamic dispatch table at each occurrence of a closed name.
This is definitionally the same dispatch on parse and extensionally the
same dispatch everywhere, by except_parse. -/
abbrev interpreted (f : String → List T → T) : Model :=
  ⟨T,fun s x => sortOK s x = true,f,fun x => x = yes⟩

def configured (cfg : Input) (k : String) (xs : List T) : T :=
  if k == "parse" then op cfg k xs else op {} k xs

abbrev stage (cfg : Input) := interpreted (configured cfg)

theorem configured_eq (cfg : Input) : configured cfg = op cfg := by
  funext k xs
  by_cases h : k = "parse"
  · subst k; rfl
  · simp [configured,h]
    exact (except_parse cfg k xs h).symm

theorem actual {cfg : Input} {g : Goal T} {xs : List (Goal T)}
    (r : JSCert.Applies (stage cfg) g xs) : JSCert.Applies (model cfg) g xs := by
  change JSCert.Applies (interpreted (op cfg)) g xs
  rw [← configured_eq]
  exact r

abbrev Accept {ty : Ty} (s : String) (x : E ty) := sortOK s x.val = true

abbrev bind (cfg : Input) {ty : Ty} {s : String} {x : E ty}
    (h : Accept s x) : B (stage cfg) s := ⟨x.val, h⟩

theorem bind_val (cfg : Input) {ty : Ty} {s : String} {x : E ty}
    (h : Accept s x) : (bind cfg h).val = x.val := rfl

theorem tru (cfg : Input) (x : T) : (stage cfg).holds x ↔ x = yes := Iff.rfl

theorem erase_eq {ty : Ty} {x y : E ty} : x = y ↔ x.val = y.val :=
  ⟨fun h => congrArg Subtype.val h,Subtype.ext⟩

theorem accept_ok {t : Ty} {s : String} {x : E t} (h : Accept s x) : x.val.ok = true := by
  cases v : x.val.ok
  · simp [Accept,sortOK,v] at h
  · rfl


/-- Some implicit typed conversions are representation-preserving on
clean payloads. An integer token would trigger a number conversion. A
prewrapped completion would not be wrapped by the old out_ter. -/
def Payload (x : T) : Prop := x.ok = true ∧ x.tag ≠ "res" ∧ ∀ i, x ≠ .z i

theorem Payload.asValue {x : T} (p : Payload x) : asVal x = x := by
  cases x <;> try rfl
  exact False.elim (p.2.2 _ rfl)

theorem Payload.normal {x : T} (p : Payload x) : Concrete.normal x = result "normal" x := by
  simp [Concrete.normal,p.2.1]

theorem raw_out (s x : T) (ok : x.ok = true) :
    op {} "out_ter" [s,x] = if s.ok then T.node "out_ter" [s,normal x] else .fault "out_ter" := by
  cases good : s.ok
  · simp [op,good]
  · rw [routedCompute {} [s,x] Total.r379 (by simp [good,ok])]
    rfl

theorem wrap (s x : T) (p : Payload x) :
    op {} "out_ter" [s,op {} "res_normal" [x]] = op {} "out_ter" [s,x] := by
  have a : op {} "res_normal" [x] = result "normal" x := by
    rw [routedCompute {} [x] Total.r472 (by simp [p.1])]
    rfl
  have b : (result "normal" x).ok = true := by
    simp [result,p.asValue,emptyLab,atom,T.ok,p.1]
  rw [a,raw_out _ _ b,raw_out _ _ p.1,p.normal]
  rfl

theorem emptyPayload : Payload (op {} "resvalue_empty" []) := by
  rw [routedAtom {} Total.r482]
  change Payload emptyRV
  exact ⟨by simp [emptyRV,atom,T.ok],by decide,fun _ => nofun⟩

theorem erase_ne {ty : Ty} {x y : E ty} : x ≠ y ↔ x.val ≠ y.val :=
  not_congr erase_eq

theorem choice {ty : Ty} (p : Prop) (x y : E ty) :
    (choose p x y).val = choose p x.val y.val := by
  unfold choose
  split <;> rfl

theorem missing_type : sortOK "Type" (atom "value") = true := by
  simp only [sortOK,atom,T.ok,List.all_nil] <;> rfl

def typeWitness (cfg : Input) : B (stage cfg) "Type" :=
  ⟨atom "value",missing_type⟩

theorem raw_miss (cfg : Input) (x : E .t_string) (b : E .t_bool)
    (miss : parseEntry cfg x.val b.val = some none) :
    ∀ p : B (stage cfg) "prog", ¬ (stage cfg).holds ((stage cfg).op "parse" [x.val,b.val,p.val]) := by
  intro p
  change op cfg "parse" [x.val,b.val,p.val] ≠ yes
  cases ok : [x.val,b.val,p.val].all T.ok
  · have bad : op cfg "parse" [x.val,b.val,p.val] = .fault "parse" := by
      simp [op,ok]
    rw [bad]
    exact nofun
  · have r : op cfg "parse" [x.val,b.val,p.val] =
        flag (parseEntry cfg x.val b.val == some (some p.val)) := by
      rw [routedCompute cfg [x.val,b.val,p.val] Total.r381 ok] <;> rfl
    rw [r,miss]
    exact nofun

theorem raw_parse (cfg : Input) (x : E .t_string) (b : E .t_bool) (p : E .t_prog)
    (ok : [x.val,b.val,p.val].all T.ok = true) (found : parses cfg x b p) :
    (stage cfg).holds ((stage cfg).op "parse" [x.val,b.val,p.val]) := by
  change op cfg "parse" [x.val,b.val,p.val] = yes
  have r : op cfg "parse" [x.val,b.val,p.val] =
      flag (parseEntry cfg x.val b.val == some (some p.val)) := by
    rw [routedCompute cfg [x.val,b.val,p.val] Total.r381 ok] <;> rfl
  unfold parses at found
  rw [r,found]
  simp [yes,flag,T.beq_iff]

theorem Payload.prim_bool {x : T} (p : Payload x) : op {} "prim_bool" [x] = x := by
  rw [routedCompute {} [x] Total.r437 (by simp [p.1])]
  exact p.asValue

theorem Payload.prim_string {x : T} (p : Payload x) : op {} "prim_string" [x] = x := by
  rw [routedCompute {} [x] Total.r440 (by simp [p.1])]
  exact p.asValue

theorem Payload.prim_number {x : T} (p : Payload x) : op {} "prim_number" [x] = x := by
  rw [routedCompute {} [x] Total.r439 (by simp [p.1])]
  exact p.asValue

theorem Payload.value_prim {x : T} (p : Payload x) : op {} "value_prim" [x] = x := by
  rw [routedCompute {} [x] Total.r1016 (by simp [p.1])]
  exact p.asValue

theorem Payload.value_object {x : T} (p : Payload x) : op {} "value_object" [x] = x := by
  rw [routedCompute {} [x] Total.r1015 (by simp [p.1])]
  exact p.asValue

theorem Payload.resvalue_value {x : T} (p : Payload x) : op {} "resvalue_value" [x] = x := by
  rw [routedCompute {} [x] Total.r485 (by simp [p.1])]
  exact p.asValue

theorem Payload.resvalue_ref {x : T} (p : Payload x) : op {} "resvalue_ref" [x] = x := by
  rw [routedCompute {} [x] Total.r484 (by simp [p.1])]
  exact p.asValue

theorem Payload.attributes_accessor_of {x : T} (p : Payload x) : op {} "attributes_accessor_of" [x] = x := by
  rw [routedCompute {} [x] Total.r89 (by simp [p.1])]
  rfl

theorem Payload.attributes_data_of {x : T} (p : Payload x) : op {} "attributes_data_of" [x] = x := by
  rw [routedCompute {} [x] Total.r100 (by simp [p.1])]
  rfl

theorem Payload.full_descriptor_some {x : T} (p : Payload x) : op {} "full_descriptor_some" [x] = x := by
  rw [routedCompute {} [x] Total.r287 (by simp [p.1])]
  rfl


theorem raw_abnormal (o : T) (ok : o.ok = true) :
    op {} "@specret_out" [atom "value",o] = T.node "specret_out" [o] := by
  rw [routedCompute {} [atom "value",o] Total.r53 (by simp [ok,atom,T.ok])]
  rfl

theorem explicit_empty : op {} "@nil" [op {} "value" []] = op {} "nil" [] := by
  rw [routedAtom {} Total.r1014,routedCompute {} [atom "value"] Total.r52 (by simp [atom,T.ok]),
    routedCompute {} [] Total.r321 rfl]
  rfl

theorem as_int : op {} "asType" [op {} "0" [],op {} "int" []] = op {} "0" [] := by
  have zero : op {} "0" [] = .z 0 := by rw [routedCompute {} [] Total.r44 rfl]; rfl
  rw [zero,routedAtom {} Total.r299,
    routedCompute {} [.z 0,atom "int"] Total.r86 (by simp [atom,T.ok])]
  rfl

theorem as_value {x : T} (p : Payload x) :
    op {} "asType" [x,op {} "value" []] = x := by
  rw [routedAtom {} Total.r1014,
    routedCompute {} [x,atom "value"] Total.r86 (by simp [atom,T.ok,p.1])]
  exact p.asValue

theorem payload_literal (d : Values.Datum) : Payload (.val (.primitive d)) :=
  ⟨by simp [T.ok], by exact (by decide : ("" : String) ≠ "res"), fun _ => nofun⟩

theorem bool_slot (cfg : Input) (x : B (stage cfg) "bool") :
    ∃ v : E .t_bool, v.val = x.val ∧ Payload v.val := by
  rcases x with ⟨x,h⟩
  change T at x
  change sortOK "bool" x = true at h
  have test : sortOK "bool" x = (x.ok && x.ty == "bool") := by
    cases ok : x.ok <;> simp only [sortOK,ok] <;> rfl
  rw [test,Bool.and_eq_true] at h
  have kind := h.2
  cases x with
  | val v =>
    cases v with
    | primitive d =>
      cases d with
      | flag b =>
        cases b
        · refine ⟨F.false_0,?_⟩
          change op {} "false" [] = flag false ∧ Payload (op {} "false" [])
          rw [routedCompute {} [] Total.r286 rfl]
          exact ⟨rfl,payload_literal (.flag false)⟩
        · refine ⟨F.true_0,?_⟩
          change op {} "true" [] = flag true ∧ Payload (op {} "true" [])
          rw [routedCompute {} [] Total.r996 rfl]
          exact ⟨rfl,payload_literal (.flag true)⟩
      | _ => exact False.elim (Bool.false_ne_true kind)
    | _ => exact False.elim (Bool.false_ne_true kind)
  | _ => exact False.elim (Bool.false_ne_true kind)

theorem number_slot (cfg : Input) (x : B (stage cfg) "number") :
    ∃ v : E .t_number, v.val = x.val ∧ Payload v.val := by
  rcases x with ⟨x,h⟩
  change T at x
  change sortOK "number" x = true at h
  have test : sortOK "number" x = (x.ok && x.ty == "number") := by
    have excluded : "number".startsWith "list " = false :=
      String.startsWith_string_eq_false_iff.mpr (by decide)
    cases ok : x.ok <;> simp only [sortOK,ok,excluded] <;> rfl
  rw [test,Bool.and_eq_true] at h
  have kind := h.2
  cases x with
  | val v =>
    cases v with
    | primitive d =>
      cases d with
      | number n => exact ⟨⟨_,.number n⟩,rfl,payload_literal (.number n)⟩
      | _ => exact False.elim (Bool.false_ne_true kind)
    | _ => exact False.elim (Bool.false_ne_true kind)
  | _ => exact False.elim (Bool.false_ne_true kind)

end JsProof.JSCert.Erasure

#print axioms JsProof.JSCert.Erasure.routedCompute
#print axioms JsProof.JSCert.Erasure.routedAtom
#print axioms JsProof.JSCert.Erasure.syntax_closed
#print axioms JsProof.JSCert.Erasure.compute_closed
#print axioms JsProof.JSCert.Erasure.except_parse
#print axioms JsProof.JSCert.Erasure.configured_eq
#print axioms JsProof.JSCert.Erasure.actual
#print axioms JsProof.JSCert.Erasure.bind_val
#print axioms JsProof.JSCert.Erasure.tru
#print axioms JsProof.JSCert.Erasure.erase_eq
#print axioms JsProof.JSCert.Erasure.accept_ok
#print axioms JsProof.JSCert.Erasure.Payload.asValue
#print axioms JsProof.JSCert.Erasure.Payload.normal
#print axioms JsProof.JSCert.Erasure.raw_out
#print axioms JsProof.JSCert.Erasure.wrap
#print axioms JsProof.JSCert.Erasure.emptyPayload
#print axioms JsProof.JSCert.Erasure.erase_ne
#print axioms JsProof.JSCert.Erasure.choice
#print axioms JsProof.JSCert.Erasure.missing_type
#print axioms JsProof.JSCert.Erasure.raw_miss
#print axioms JsProof.JSCert.Erasure.raw_parse
#print axioms JsProof.JSCert.Erasure.Payload.prim_bool
#print axioms JsProof.JSCert.Erasure.Payload.prim_string
#print axioms JsProof.JSCert.Erasure.Payload.prim_number
#print axioms JsProof.JSCert.Erasure.Payload.value_prim
#print axioms JsProof.JSCert.Erasure.Payload.value_object
#print axioms JsProof.JSCert.Erasure.Payload.resvalue_value
#print axioms JsProof.JSCert.Erasure.Payload.resvalue_ref
#print axioms JsProof.JSCert.Erasure.Payload.attributes_accessor_of
#print axioms JsProof.JSCert.Erasure.Payload.attributes_data_of
#print axioms JsProof.JSCert.Erasure.Payload.full_descriptor_some
#print axioms JsProof.JSCert.Erasure.raw_abnormal
#print axioms JsProof.JSCert.Erasure.explicit_empty
#print axioms JsProof.JSCert.Erasure.as_int
#print axioms JsProof.JSCert.Erasure.as_value
#print axioms JsProof.JSCert.Erasure.payload_literal
#print axioms JsProof.JSCert.Erasure.bool_slot
#print axioms JsProof.JSCert.Erasure.number_slot
