import ObjectIntlOptionAbort

/-!
Successive conversion failures with a reused ordinary object or
a new literal on every iteration. Values and method identities are
reserved at distinct slots before the sequence. User code cannot
inspect the projection between assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Options.Coercion
def series : List Kind := [.string,.value,.hook,.symbol]

inductive Updated (s : Service) (omitted : Bool) (id sym : SymbolId) (x : Getter) :
    Store → Kind → List Kind → Prop where
  | done : Updated s omitted id sym x h k []
  | next : h.node 13 = some o → Data x o (Kind.valueAt sym k) →
      (∀ call, Set call h 13 x.name (Kind.valueAt sym n) (.object 13) 1 (.normal true,t)) →
      Attempt s omitted id sym x t 13 n →
      Updated s omitted id sym x (leave t n) n ks →
      Updated s omitted id sym x h k (n::ks)

inductive Inline (s : Service) (omitted : Bool) (id sym : SymbolId) (x : Getter) :
    Store → List Kind → Prop where
  | done : Inline s omitted id sym x h []
  | next : h.allocate (x.literalBag (Kind.valueAt sym k)) = (i,t) →
      h.node i = none → Attempt s omitted id sym x t i k →
      Inline s omitted id sym x (leave t k) ks →
      Inline s omitted id sym x h (k::ks)

def start (id sym : SymbolId) (x : Getter) : Store :=
  ⟨base id ++ [x.literalBag (Kind.valueAt sym .string)],()⟩

def Observed (s : Service) (omitted : Bool) (id sym : SymbolId) (x : Getter) (inline : Bool) :=
  if inline then Inline s omitted id sym x ⟨base id ++ [],()⟩ series
  else Attempt s omitted id sym x (start id sym x) 13 .string ∧
    Updated s omitted id sym x (leave (start id sym x) .string) .string [.value,.hook,.symbol]

variable {s : Service} {omitted : Bool} {id sym : SymbolId}
  {x : Getter} {h : Store} {o : Object} {k : Kind}

theorem reused (service : valid s omitted = true) (ok : admitted s x = true)
    (l : Layout id h) (bag : h.node 13 = some o) (d : Data x o (Kind.valueAt sym k))
    (ks : List Kind) : Updated s omitted id sym x h k ks := by
  induction ks generalizing h o k with
  | nil => exact .done
  | cons n ns ih =>
    let new := o.put x.name (.fresh (Kind.valueAt sym n))
    have stored := Heap.node_setNode bag new
    have data := (d.update bag (Kind.valueAt sym n) reject).2
    have ready := l.replace new
    exact .next bag d (fun call => (d.update bag _ call).1)
      (attempted service ok ready stored data)
      (ih (ready.leave n) (retained stored n) data)

theorem inline_values (service : valid s omitted = true) (ok : admitted s x = true)
    (l : Layout id h) (ks : List Kind) : Inline s omitted id sym x h ks := by
  induction ks generalizing h with
  | nil => exact .done
  | cons k ks ih =>
    let obj := x.literalBag (Kind.valueAt sym k)
    exact .next rfl (h.allocate_fresh obj)
      (attempted service ok (l.alloc obj) (h.node_allocate obj) (literal_data x _))
      (ih ((l.alloc obj).leave k))

theorem observed (service : valid s omitted = true) (ok : admitted s x = true)
    (id sym : SymbolId) (inline : Bool) : Observed s omitted id sym x inline := by
  cases inline with
  | true => exact inline_values service ok (initial id []) series
  | false =>
    have l : Layout id (start id sym x) := initial _ _
    have bag : (start id sym x).node 13 = some (x.literalBag (Kind.valueAt sym .string)) := rfl
    exact ⟨attempted service ok l bag (literal_data x _),
      reused service ok (l.leave .string) (retained bag .string) (literal_data x _) _⟩

end JsProof.Objects.Intl.Options.Coercion
