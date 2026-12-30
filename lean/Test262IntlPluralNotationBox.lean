import Test262IntlPluralNotationInput
import Test262StringCallArgument
import Test262IntlPluralMembersCalls

/-!
Use the existing ordinary String wrapper constructor and its [[StringData]] access. For the exception labels evaluate ToString before the callback and repeat it for GetOption. Empty Array.toString uses join, while the object literal uses the ordinary built-in tag.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlPluralNotation
open Values Objects


open Intl.Options (ascii)
open Objects.Intl.PluralNotation
open Objects.Intl.OptionsProjected (Form)
open GeneratorMeta (V Store str num flag)
open IntlPluralMembers (frame conversion)
open IntlSegmentString (codec)
open StringCalls (Input)
open StringScripts (World)

def wrapped (f : Form) :=
  Input.string true (.simple (.atom (.datum (.text (ascii f.tag)))))

def boxWorld (f : Form) : World :=
  let (i,t) := StringCalls.initial.allocate (StringScripts.proto 13)
  {t with extra.wrappers := [(i,str f.tag)]}

def self := Objects.Value.object StringCalls.initial.nodes.length

structure Wrapped (f : Form) : Prop where
  made : (wrapped f).eval StringCalls.initial = some (self,boxWorld f)
  held : StringCalls.contents (boxWorld f) self = some (ascii f.tag)
  converted : Strings.Coerced StringCalls.ops (boxWorld f) self .string StringCalls.ops.codec.asText
    (.normal (ascii f.tag),boxWorld f)
  validated : Intl.Options.convert StringCalls.ops mode.choices self (boxWorld f) =
    some (.normal (.accepted (ascii f.tag)),boxWorld f)
  observed : Query.Good ⟨f,.omit⟩

theorem boxed (f : Form) : Wrapped f := by
  refine ⟨?_,?_,Strings.coerce_iff.mp ?_,?_,each _⟩
  all_goals cases f <;> kernel_rfl

def ops : Strings.Ops Unit := ⟨codec,conversion,Symbols.Constant.toPrimitive.id,fun _ _ => none⟩

inductive Bad where
  | capital | accent | numeric | bool | null | object | array | empty
  deriving Repr, Lean.ToExpr, DecidableEq

def accentText : Text := [115,116,229,110,100,97,114,100]

def Bad.value : Bad → V
  | .capital => str "COMPACT"
  | .accent => .primitive (.text accentText)
  | .numeric => num 123
  | .bool => flag false
  | .null => .primitive .null
  | .object => .object 19
  | .array => .object 20
  | .empty => str ""

def Bad.label : Bad → Text
  | .capital => ascii "COMPACT"
  | .accent => accentText
  | .numeric => ascii "123"
  | .bool => ascii "false"
  | .null => ascii "null"
  | .object => ascii "[object Object]"
  | .array | .empty => []

def bad : List Bad := [.capital,.accent,.numeric,.bool,.null,.object,.array,.empty]

structure Rejected (x : Bad) : Prop where
  label : Strings.Coerced ops frame x.value .string codec.asText (.normal x.label,frame)
  notAllowed : ∀ choice ∈ mode.choices, ascii choice ≠ x.label
  outcome : Intl.Options.convert ops mode.choices x.value frame =
    some (.normal .rangeError,frame)

theorem rejected (x : Bad) : Rejected x := by
  refine ⟨Strings.coerce_iff.mp ?_,Intl.Options.rejected ?_,?_⟩
  all_goals cases x <;> kernel_rfl

theorem symbol (i : SymbolId) :
    Intl.Options.convert ops mode.choices (.symbol i) frame = some (.typeError,frame) := rfl

end JsProof.Test262.IntlPluralNotation
