import JSitePlainFields

/-! A failed read of an optional field produces a fault, never a new
symbol. Definedness and rejection of that fault are checked separately. -/
namespace JsProof.JSCert.Typed.NoSymbols
open Concrete Objects Total
set_option maxRecDepth 18000
set_option maxHeartbeats 125000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem make_descriptor_intro_empty_0 : Free F.descriptor_intro_empty_0.val := by
  apply produced (k:="descriptor_intro_empty") (xs:=[]) (y:=.fields {}) r162 rfl
  intro _ h
  cases h

theorem make_descriptor_intro_data_4 (a : E .t_value) (w e c : E .t_bool)
    (ok : (F.descriptor_intro_data_4 a w e c).val.ok = true) (h : Free a.val) :
    Free (F.descriptor_intro_data_4 a w e c).val := by
  obtain ⟨v,eq⟩ := Stored.typed a.property (Site.first
    (Site.inputs "descriptor_intro_data" [a.val,w.val,e.val,c.val] ok))
  rw [eq,Free] at h
  apply produced (k:="descriptor_intro_data") (xs:=[a.val,w.val,e.val,c.val])
    (y:=.fields (.full (.data v (w.val==yes) (e.val==yes) (c.val==yes)))) r161 (by rw [eq]; rfl)
  exact Fields.replace (v:=v) h rfl

theorem make_descriptor_of_attributes_1 (a : E .t_attributes)
    (ok : (F.descriptor_of_attributes_1 a).val.ok = true) (h : Free a.val) :
    Free (F.descriptor_of_attributes_1 a).val := by
  obtain ⟨d,eq⟩ := Stored.typed a.property (Site.first (Site.inputs "descriptor_of_attributes" [a.val] ok))
  rw [eq,Free] at h
  exact produced (k:="descriptor_of_attributes") (xs:=[a.val]) (y:=.fields (.full d)) r166
    (by rw [eq]; rfl) h.full

theorem make_descriptor_value_1 (a : E .t_descriptor)
    (ok : (F.descriptor_value_1 a).val.ok = true) (h : Free a.val) :
    Free (F.descriptor_value_1 a).val := by
  obtain ⟨f,eq⟩ := Stored.typed a.property (Site.first (Site.inputs "descriptor_value" [a.val] ok))
  rw [eq,Free] at h
  apply produced (k:="descriptor_value") (xs:=[a.val]) (y:=opt T.val f.value) r167 (by rw [eq]; rfl)
  cases e : f.value with
  | none => trivial
  | some v => exact Free.wrap (x:=.val v) (h v e)

theorem optionalValue {x : T} (h : Free x) {f : Properties.Fields}
    (read : readOpt T.value? x = some f.value) : Fields f := by
  intro v eq
  rw [eq] at read
  unfold readOpt at read
  split at read
  · cases read
  · have good := h.part 0
    cases e : x.atN 0 with
    | val y =>
      rw [e] at read good
      cases read
      exact good
    | _ => rw [e] at read; cases read

theorem onCompute {k : String} {xs : List T}
    (r : route k xs.length = some (k,xs.length,"compute"))
    (out : Free ((compute {} k xs).getD (.fault k))) : Free (op {} k xs) := by
  by_cases ready : xs.all T.ok = true
  · unfold route at r
    simpa [op,ready,r] using out
  · simp [op,ready,Free]

theorem introFields (v w g s e c : T) (h : Free v) :
    Free (op {} "descriptor_intro" [v,w,g,s,e,c]) := by
  apply onCompute (k:="descriptor_intro") (xs:=[v,w,g,s,e,c]) r160
  have num : numeric "descriptor_intro" [v,w,g,s,e,c] = none := rfl
  have desc : descriptors "descriptor_intro" [v,w,g,s,e,c] = (do
    return T.fields {
      value := ← readOpt T.value? v, writable := ← readOpt T.bool? w,
      getter := ← readOpt T.acc? g, setter := ← readOpt T.acc? s,
      enumerable := ← readOpt T.bool? e, configurable := ← readOpt T.bool? c}) := rfl
  unfold compute
  rw [num,desc]
  cases hv : readOpt T.value? v with
  | none => trivial
  | some val =>
    cases readOpt T.bool? w with
    | none => trivial
    | some wr =>
      cases readOpt T.acc? g with
      | none => trivial
      | some get =>
        cases readOpt T.acc? s with
        | none => trivial
        | some set =>
          cases readOpt T.bool? e with
          | none => trivial
          | some en =>
            cases readOpt T.bool? c with
            | none => trivial
            | some conf =>
              exact optionalValue (f:={ value := val, writable := wr, getter := get,
                                        setter := set, enumerable := en, configurable := conf }) h hv

theorem make_descriptor_intro_6 (v : E (.opt .t_value)) (w : E (.opt .t_bool))
    (g s : E (.opt .t_value)) (e c : E (.opt .t_bool)) (h : Free v.val) :
    Free (F.descriptor_intro_6 v w g s e c).val :=
  introFields v.val w.val g.val s.val e.val c.val h

theorem retainFields {k : String} {a : Ty} {α : Type}
    (r : route k 2 = some (k,2,"compute"))
    (decode : T → Option α) (change : Properties.Fields → Option α → Properties.Fields)
    (step : ∀ (f : Properties.Fields) (v : T),
      compute {} k [.fields f,v] = ((readOpt decode v).bind (fun x => some (.fields (change f x))) <|> none))
    (x : E .t_descriptor) (y : E (.opt a)) (ok : (op {} k [x.val,y.val]).ok = true)
    (p : ∀ f, x.val = .fields f → ∀ z, readOpt decode y.val = some z → Fields (change f z)) :
    Free (op {} k [x.val,y.val]) := by
  obtain ⟨f,eq⟩ := Stored.typed x.property (Site.first (Site.inputs _ _ ok))
  apply onCompute (k:=k) (xs:=[x.val,y.val]) r
  rw [eq,step]
  cases read : readOpt decode y.val with
  | none => trivial
  | some z => exact p f eq z read

theorem make_descriptor_with_configurable_2 (x : E .t_descriptor) (y : E (.opt .t_bool))
    (ok : (F.descriptor_with_configurable_2 x y).val.ok = true) (h : Free x.val) :
    Free (F.descriptor_with_configurable_2 x y).val := by
  apply retainFields (k:="descriptor_with_configurable") r168 T.bool? (fun f z => {f with configurable := z})
    (fun _ _ => rfl) x y ok
  intro _ eq _ _
  rw [eq,Free] at h
  exact h.stays rfl

theorem make_descriptor_with_enumerable_2 (x : E .t_descriptor) (y : E (.opt .t_bool))
    (ok : (F.descriptor_with_enumerable_2 x y).val.ok = true) (h : Free x.val) :
    Free (F.descriptor_with_enumerable_2 x y).val := by
  apply retainFields (k:="descriptor_with_enumerable") r169 T.bool? (fun f z => {f with enumerable := z})
    (fun _ _ => rfl) x y ok
  intro _ eq _ _
  rw [eq,Free] at h
  exact h.stays rfl

theorem make_descriptor_with_get_2 (x : E .t_descriptor) (y : E (.opt .t_value))
    (ok : (F.descriptor_with_get_2 x y).val.ok = true) (h : Free x.val) :
    Free (F.descriptor_with_get_2 x y).val := by
  apply retainFields (k:="descriptor_with_get") r170 T.acc? (fun f z => {f with getter := z})
    (fun _ _ => rfl) x y ok
  intro _ eq _ _
  rw [eq,Free] at h
  exact h.stays rfl

theorem make_descriptor_with_set_2 (x : E .t_descriptor) (y : E (.opt .t_value))
    (ok : (F.descriptor_with_set_2 x y).val.ok = true) (h : Free x.val) :
    Free (F.descriptor_with_set_2 x y).val := by
  apply retainFields (k:="descriptor_with_set") r171 T.acc? (fun f z => {f with setter := z})
    (fun _ _ => rfl) x y ok
  intro _ eq _ _
  rw [eq,Free] at h
  exact h.stays rfl

theorem make_descriptor_with_value_2 (x : E .t_descriptor) (y : E (.opt .t_value))
    (ok : (F.descriptor_with_value_2 x y).val.ok = true) (h : Free y.val) :
    Free (F.descriptor_with_value_2 x y).val := by
  apply retainFields (k:="descriptor_with_value") r172 T.value? (fun f z => {f with value := z})
    (fun _ _ => rfl) x y ok
  intro _ _ _ read
  exact optionalValue h read

theorem make_descriptor_with_writable_2 (x : E .t_descriptor) (y : E (.opt .t_bool))
    (ok : (F.descriptor_with_writable_2 x y).val.ok = true) (h : Free x.val) :
    Free (F.descriptor_with_writable_2 x y).val := by
  apply retainFields (k:="descriptor_with_writable") r173 T.bool? (fun f z => {f with writable := z})
    (fun _ _ => rfl) x y ok
  intro _ eq _ _
  rw [eq,Free] at h
  exact h.stays rfl

end JsProof.JSCert.Typed.NoSymbols
