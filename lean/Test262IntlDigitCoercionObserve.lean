import Test262IntlDigitCoercionRead
import Test262IntlDigitCoercionNumeric
import ObjectIntlLegacy
import ObjectIntlDigitPair

/-!
A fresh projection of resolvedOptions with the selected own data property. Other result properties may be arbitrary. The wrapper fallback is irrelevant on the branded receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitCoercion
open Values Objects


open Intl
open Intl.Digits.Operand
open Intl.Options (ascii field)
open IntlLocaleRange (codec)

def receiver : GeneratorMeta.Store := ⟨[{},{}],()⟩
def payload (o : Object) (m : Mode) (v : Objects.Value) := o.put (field m.last) (.fresh v)
def observed (o : Object) (m : Mode) (v : Objects.Value) :=
  (receiver.allocate (payload o m v)).2

def readback (ops : Legacy.Ops Unit) (enabled : Bool) (o : Object) (m : Mode) (v : Objects.Value) :=
  Legacy.method ops enabled .number (Intl.register (fun _ _ => false) 1 .number)
    (.object 1) [] receiver fun _ _ h =>
      let (i,t) := h.allocate (payload o m v)
      some (.normal (.object i : Objects.Value),t)

structure Shows (m : Mode) (v : Objects.Value) : Prop where
  projected : ∀ ops enabled o, readback ops enabled o m v =
    some (.normal (.object 2),observed o m v)
  present : ∀ o, Search (observed o m v) 2 (field m.last) 1 (some ⟨2,.fresh v⟩)
  got : ∀ call o, Get call (observed o m v) 2 (field m.last) (.object 2) 1
    (.normal v,observed o m v)

theorem shows (m : Mode) (v : Objects.Value) : Shows m v := by
  have find := fun o => (show Search (observed o m v) 2 (field m.last) 1 (some ⟨2,.fresh v⟩)
    from .own (Heap.node_allocate _ _) (Object.own_put ..))
  refine ⟨?_,find,fun _ o => ⟨_,find o,.data⟩⟩
  intro ops enabled o
  rw [readback,Legacy.method,Legacy.branded (f:=.number) rfl]
  rfl

def target (m : Mode) (x : Source) : Wanted :=
  match m with
  | .increment => .num x.step
  | .trailing => .str (ascii (if x = .strip ∨ x = .byText then "stripIfInteger" else "auto"))

def Trial.accepted (m : Mode) (t : Trial) :=
  accepts m t.input && decide (target m t.input = t.expected)

end JsProof.Test262.IntlDigitCoercion
