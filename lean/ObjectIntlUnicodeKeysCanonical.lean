import ObjectIntlUnicodeKeysGenerator
import ObjectIntlSubclassSetup
import ObjectIntlLocaleKind
import ObjectIntlLocaleList

/-!
UTS #35 ukey and type productions for a single key after the English
base. CLDR 48 common/bcp47/collation.xml lists yes as a true alias for
kb, kc, kh, kk and kn. The explicit true type then disappears. A bare key
survives this step. No assumption on the languages supported by Intl is used.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.UnicodeKeys
open Values (Text)
open Options (ascii field)
open LocaleOptions (typePart)
open Subclass (Memory method proto ctor uses Uses created basis)
open Temporal.Target (plain)

inductive Form where
  | truth | yes
  deriving DecidableEq, Lean.ToExpr, Repr

def word : Form → Text
  | .truth => ascii "true"
  | .yes => ascii "yes"

def aliases := ["kb","kc","kh","kk","kn"].map ascii

def yesAlias (k : Text) :=
  decide (k = [107,98]) || decide (k = [107,99]) || decide (k = [107,104]) ||
    decide (k = [107,107]) || decide (k = [107,110])

def role (k value : Text) :=
  if value = ascii "yes" ∧ yesAlias k = true then ascii "true" else value

def keep (k value : Text) :=
  let v := role k value
  if v = ascii "true" then [] else v

def short (k : Text) := ascii "en-u-" ++ k
def long (k value : Text) := short k ++ (45 :: value)

def output (k value : Text) :=
  let slot := keep k value
  if slot = [] then short k else long k slot

def actual (f : Form) (k : Text) := output k (word f)

def listed (tests : List Text) (k : Text) := tests.any fun v => decide (k = v)

def expected (tests : List Text) (f : Form) (k : Text) :=
  match f with
  | .truth => short k
  | .yes => if listed tests k then short k else long k (word f)

theorem aliases_equivalent (k : Text) : listed aliases k = yesAlias k := by
  change (decide (k = [107,98]) || (decide (k = [107,99]) || (decide (k = [107,104]) ||
    (decide (k = [107,107]) || (decide (k = [107,110]) || false))))) = _
  rw [yesAlias,Bool.or_false]
  simp only [Bool.or_assoc]

theorem normalized (f : Form) (k : Text) {tests : List Text}
    (table : f = .yes → tests = aliases) : actual f k = expected tests f k := by
  cases f with
  | truth => rfl
  | yes =>
    rw [expected,table rfl,aliases_equivalent,actual,output,keep,role]
    cases yesAlias k <;> rfl

structure Syntax (f : Form) (s : Text) : Prop where
  english : Language.language (ascii "en") = true
  extension : ∃ a b, s = long [a,b] (word f) ∧ ukey a b
  value : typePart (word f) = true

theorem syntax_ok (f : Form) {n} (small : n < 936) : Syntax f (long (key n) (word f)) :=
  ⟨rfl,⟨_,_,rfl,legal small⟩,by cases f <;> rfl⟩

def initial := (basis "toString" false).heap
def brand := register (fun _ _ => false) 6 .locale
def world := Subclass.created initial 2
def stringify (v : Text) := enter brand Service.locale.name (.object 6) [] world
  fun _ _ h => some (.normal (Locales.text v),h)

structure Call (f : Form) (k e : Text) : Prop where
  grammar : Syntax f (long k (word f))
  allocate : Uses .locale initial 3 2 [Locales.text (long k (word f))]
  lookup : Get plain world 6 (field "toString") (.object 6) 2 (.normal (.object 4),world)
  active : initialized brand Service.locale.name (.object 6) = true
  returned : stringify (actual f k) = some (.normal (Locales.text e),world)
  observed : actual f k = e

theorem call (f : Form) {n} (small : n < 936) {tests : List Text}
    (table : f = .yes → tests = aliases) : Call f (key n) (expected tests f (key n)) := by
  have same := normalized f (key n) table
  refine ⟨syntax_ok f small,uses _ _ ⟨_,.own (o:=ctor) rfl (Object.own_put _ _ _),.data⟩,
    ?_,initialized_here _ _ _,?_,same⟩
  · have own : (proto "toString" false).own (field "toString") =
        some (.data (.object 4) true false true) := Object.own_put _ _ _
    exact ⟨_,.parent (o:={prototype:=some 2}) rfl rfl rfl (.own (o:=proto "toString" false)
      rfl own),.data⟩
  · rw [same]
    rfl

end JsProof.Objects.Intl.UnicodeKeys
