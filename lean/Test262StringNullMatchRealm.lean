import Test262StringFlagsLookup
import ObjectStringFirstPatternLaws
import Test262StringNullHookInput
import Test262StringSplit

/-! RegExpCreate after the original object's null hook. The fresh
ordinary object first has an undefined writable lastIndex. Converting
the source sees that intermediate heap. Initialization stores +0 and
records the empty flag string on the branded object. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.StringNullMatch
open Objects
open Values (Text)
open StringScripts (World proto)
open StringNullHook (heap ops text pattern)
open StringFlags (prototype getter)
open PrimitiveHome (key)

inductive Kind where
  | matching
  | search
  deriving Lean.ToExpr, Repr, DecidableEq

def Kind.method : Kind → Strings.Protocol.Method
  | .matching => .matching
  | .search => .search

def Kind.inherited : Kind → ObjectId
  | .matching => StringFlags.matcher
  | .search => StringNullHook.search

def base (k : Kind) := heap k.method.hook none
def start (k : Kind) : StringFlags.Realm := ⟨base k,{}⟩
def fresh : ObjectId := 41
def self := Objects.Value.object fresh
def index := key "lastIndex"
def zero := Objects.Value.primitive (.number .posZero)
def uninitialized := proto prototype [(index,.data .undef true false false)]
def blank (k : Kind) := ((base k).allocate uninitialized).2
def ready (k : Kind) := (StringFlags.create (start k) []).2
def world (k : Kind) := (ready k).heap
def call (k : Kind) := getter (ready k).scope

structure Allocated (k : Kind) : Prop where
  free : (base k).node fresh = none
  position : ((base k).allocate uninitialized).1 = fresh
  raw : (blank k).node fresh = some uninitialized
  define : Objects.Properties.Applied (proto prototype) index
    { writable := some true, enumerable := some false, configurable := some false } uninitialized
  initialSet : Objects.Set StringScripts.getter (blank k) fresh index zero self 3
    (.normal true,world k)
  own : (world k).node fresh = some StringFlags.literal
  brand : StringFlags.original (ready k).scope fresh = some []

theorem allocated (k : Kind) : Allocated k := by
  cases k <;> exact ⟨rfl,rfl,rfl,Objects.Properties.define_iff.mp rfl,
    set_iff.mpr rfl,rfl,rfl⟩

theorem converted (k : Kind) (ok : Strings.allowed q = true) :
    let lib := (ops q none).strings
    Strings.Coerced lib (blank k) pattern .string lib.codec.asText (.normal q,blank k) := by
  refine .value (x := text q) (t := blank k) ?_ ?_
  · apply Conversion.Exotic.FromObject.fallback (method := .undef) (t := blank k)
    · cases k <;> rfl
    · rfl
    · exact .immediate (.called (t := blank k) (v := .object StringNullHook.convert)
        (out := (.normal (text q),blank k)) (by cases k <;> rfl) rfl rfl)
  · change (if Strings.allowed q then some (Objects.Completion.normal q) else none) = _
    rw [ite_eq_left ok]

structure Created (k : Kind) (s q : Text) : Prop where
  standard : StringEdition.Listed k.method
  lookup : ∀ ed, Strings.Protocol.Executed ed (ops q none)
    (StringNullHook.request k.method s .undef) (base k) (.normal none,base k)
  subject : Strings.toText (ops q none).strings (base k) (text s) = some (.normal s,base k)
  birth : Allocated k
  source : Strings.toText (ops q none).strings (blank k) pattern = some (.normal q,blank k)
  inherited : Get (call k) (world k) fresh (StringNullHook.key k.method.hook) self 3
    (.normal (.object k.inherited),world k)
  string : Strings.toText (ops q none).strings (world k) (text s) = some (.normal s,world k)

theorem created (k : Kind) (small : Strings.allowed s = true) (ok : Strings.allowed q = true) :
    Created k s q :=
  ⟨StringEdition.listed _,StringNullHook.absent k.method s q none .undef,
    Strings.MatchCreation.primitive small ..,allocated k,Strings.coerce_iff.mpr (converted k ok),
    by cases k <;> exact get_iff.mpr rfl,Strings.MatchCreation.primitive small ..⟩

end JsProof.Test262.StringNullMatch
