import ObjectIntlLocaleLikelyCall

/-!
Require [[InitializedLocale]] on the source and the result of maximize
or minimize. Fresh Locale construction leaves all earlier objects intact.
The unchanged extension suffix is passed through as a separate parameter.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLikely
open Options (ascii)
variable {S : Type}

def write (slots : Slots) (v : Value) (h : Heap S) (c : Canonical) (extra : String) :=
  enter slots Service.locale.name v [] h fun _ _ t =>
    some (.normal (Locales.text (ascii (c.name ++ extra))),t)

def transform (d : Table) (op : Operation) (c : Canonical) (extra : String)
    (slots : Slots) (v : Value) (h : Heap S) (p : ObjectId) : Option (Outcome S Value) :=
  enter slots Service.locale.name v [] h fun _ _ t =>
    let (j,u) := Info.allocated p t
    write (register slots j .locale) (.object j) u (step d op c) extra

def run (d : Table) (op : Operation) (c : Canonical) (extra : String)
    (slots : Slots) (v : Value) (h : Heap S) (p : ObjectId) :=
  match op with
  | .printed => write slots v h c extra
  | _ => transform d op c extra slots v h p

inductive Output (h : Heap S) (p : ObjectId) : Operation → Heap S → Prop where
  | reading : Output h p .printed h
  | fresh {op : Operation} {t : Heap S} : op ≠ .printed →
    h.node h.nodes.length = none → t.node h.nodes.length = some { prototype:=some p } →
    (∀ i o, h.node i = some o → t.node i = some o) → Output h p op t

def Called (d : Table) (c : Check) (extra : String) :=
  ∀ (S : Type) (slots : Slots) (i p : ObjectId) (h : Heap S),
    slots i Service.locale.name = true →
    ∃ t, run d c.op c.before.canonical extra slots (.object i) h p =
      some (.normal (Locales.text (ascii (c.expected ++ extra))),t) ∧ Output h p c.op t

theorem transformed (d : Table) (op : Operation) (c : Canonical) (extra : String)
    {slots : Slots} {i : ObjectId} (h : Heap S) (p : ObjectId)
    (valid : slots i Service.locale.name = true) :
    transform d op c extra slots (.object i) h p =
      some (.normal (Locales.text (ascii ((step d op c).name ++ extra))),(Info.allocated p h).2) := by
  rw [transform,accepts valid]
  change write _ _ _ _ _ = _
  have ready : register slots h.nodes.length .locale h.nodes.length
      Service.locale.name = true := initialized_here slots _ .locale
  rw [write,accepts ready]; rfl

theorem called {d : Table} {c : Check} (valid : Proven c)
    (matchesData : Agrees d c.before.canonical.base) (extra : String) : Called d c extra := by
  intro S slots i p h entered
  have result := valid.answer d matchesData extra
  rw [observed,Check.answer] at result
  rw [← result]
  cases op : c.op with
  | printed =>
    refine ⟨h,?_,.reading⟩
    rw [run,write,accepts entered];rfl
  | maximum | minimum =>
    exact ⟨_,transformed d _ _ _ _ _ entered,.fresh (fun e => by cases e)
      (h.allocate_fresh {prototype := some p}) (h.node_allocate _) (fun _ _ hit => Heap.allocate_preserves hit _)⟩

end JsProof.Objects.Intl.LocaleLikely
