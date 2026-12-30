import Test262IntlPluralNotationBox

/-!
Project the literal option object into the same heap as the supplied value. Read localeMatcher and type before notation. A failed conversion returns without reading compactDisplay or the digit options.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralNotation
open Values Objects


open Objects.Intl
open PluralNotation (mode)
open Options (field convert keys Decision)
open OptionsProjected (Form)
open GeneratorMeta (V str)
open IntlPluralMembers (frame)

def target := field "notation"
def property (x : V) : Object := {prototype:=some 0,properties:=[(target,.fresh x)]}

variable {S : Type}

def select (o : Strings.Ops S) (h : Heap S) (x : V) :=
  let (i,t) := h.allocate (property x)
  Options.select .plural (fun _ _ _ s => (.typeError,s)) i target
    (convert o mode.choices) (keys .plural) t

def Seen (o : Strings.Ops S) (h : Heap S) (v : V) (result : Objects.Completion Decision) :=
  select o h v = some (result,(h.allocate (property v)).2)

theorem supplied (f : Form) :
    Seen ops frame (str f.tag) (.normal (.accepted (Options.ascii f.tag))) := by
  unfold Seen
  cases f <;> kernel_rfl

theorem newString (f : Form) :
    Seen StringCalls.ops (boxWorld f) self (.normal (.accepted (Options.ascii f.tag))) := by
  unfold Seen
  cases f <;> kernel_rfl

theorem invalid (x : Bad) : Seen ops frame x.value (.normal .rangeError) := by
  unfold Seen
  cases x <;> kernel_rfl

theorem rejectedSymbol (i : SymbolId) : Seen ops frame (.symbol i) .typeError := rfl

end JsProof.Test262.IntlPluralNotation
