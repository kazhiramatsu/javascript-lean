import Test262IntlSegmentsRealm
import Test262NumberText
import ObjectStringConversion
import ObjectArrayJoinDispatch
import ObjectArrayDenseForEach
import ObjectTag

/-!
A two-tier acyclic literal heap. Primitive elements of the nested array go through the string codec. The surrounding arguments array may contain that array or an ordinary object. Its join dispatch executes the same first-tier coercion as Segmenter.segment.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlSegmentString
open Values Objects


set_option exponentiation.threshold 4096
open GeneratorMeta (V Store str num key fn)
open IntlConstruction (functionProto toStringId calls plain)
open IntlSegments (started slots segmenterId segmentsProto)
open ArrayCallback.Dense (buffer)
abbrev Render := Intl.Segments.ToText Unit

def cell (s : Text) : V := .primitive (.text s)
def codec : Strings.Codec := ⟨NumberText.render,fun _ => none,NumericText.toNumber⟩
def pair := [str "a",str "b"]

def parent := (plain.put Conversion.toStringKey (.data (.object 17) true false true)).put
  ArrayJoin.joinKey (.data (.object 18) true false true)

def scene (args : List V) : Store :=
  let h := (started.allocate parent).2
  let h := (h.allocate (fn functionProto "toString" 0)).2
  let h := (h.allocate (fn functionProto "join" 1)).2
  let h := (h.allocate plain).2
  let h := (h.allocate (buffer (some 16) pair)).2
  (h.allocate (buffer (some 16) args)).2

def tags : Tagging.Operations Unit where
  realm := ⟨0,fun _ => none,fun s _ _ => s⟩
  brands := ⟨fun _ _ => false,fun _ _ => .ordinary⟩
  slots := fun _ _ => {}
  get h i k v := get calls h i k v 3

def primitive (h : Store) (v : V) := (codec.asText v).map fun r => (r,h)
def join (render : Render) : ArrayJoin.Ops Unit where
  base := ArraySearch.ordinary calls (fun _ _ => none) (fun h v => do
    let .primitive (.number n) := v | none
    return (.normal (ArraySearch.truncate n),h))
  text := render

def dispatch (render : Render) : ArrayJoin.Dispatch Unit where
  base := (join render).base
  callable _ fn := decide (fn = .object 18)
  call h fn v args := do
    guard (fn = .object 18 ∧ args = [])
    return (← ArrayJoin.invoke (join render) h v .undef 2).map cell
  intrinsic := .object toStringId

def conversion (render : Render) : Conversion.Operations Unit where
  get h i k := Objects.get calls h i k (.object i) 3
  callable _ f := decide (f = .object toStringId ∨ f = .object 17)
  call h f self args :=
    match f,self,args with
    | .object 9,.object 19,[] => Tagging.run tags h self
    | .object 17,.object i,[] => ArrayJoin.stringify (dispatch render) h (.object i)
    | _,_,_ => none

def ops (render : Render) : Strings.Ops Unit :=
  ⟨codec,conversion render,Symbols.Constant.toPrimitive.id,fun _ _ => none⟩

def asInput := Strings.toText (ops primitive)
def asMessage := Strings.toText (ops asInput)

theorem object_tag (args) :
    Tagging.Describes tags (scene args) (.object 19) (.normal (str "[object Object]"),scene args) :=
  Tagging.sound rfl

theorem pair_join (args) :
    ArrayJoin.Stringifies (dispatch primitive) (scene args) (.object 20)
      (.normal (str "a,b"),scene args) ∧
    ∃ work, ArrayJoin.Executes (join primitive) (scene args) (.object 20)
      .undef (.normal [97,44,98],scene args) work ∧ work ≤ 2 :=
  ⟨ArrayJoin.stringify_iff.mp rfl,ArrayJoin.invoke_iff.mp rfl⟩

theorem object_converted (args) :
    asInput (scene args) (.object 19) = some (.normal (GeneratorMeta.ascii "[object Object]"),scene args) := rfl

theorem array_converted (args) :
    asInput (scene args) (.object 20) = some (.normal [97,44,98],scene args) := rfl

theorem symbol (id : SymbolId) :
    Intl.Segments.segment segmentsProto slots (.object segmenterId)
      (.symbol id) (scene []) asInput = some (.typeError,scene []) := rfl

end JsProof.Test262.IntlSegmentString
