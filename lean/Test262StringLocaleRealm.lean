import ObjectStringLocaleASCII
import Test262StringCaseLegacyRead
import Test262Methods

/-! Initial locale methods have their own keys. Their assignment and
subsequent resolution use ordinary reads and writes. Both lookups in
the intrinsic table are independent of any expectation. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.StringLocale
open Objects
open Strings.Casing (Direction)
open StringScripts (World)
open StringCalls (origin)

def name : Direction → String
  | .lower => "toLocaleLowerCase"
  | .upper => "toLocaleUpperCase"

def direction : String → Option Direction
  | "toLocaleLowerCase" => some .lower
  | "toLocaleUpperCase" => some .upper
  | _ => none

theorem recognized (d : Direction) : direction (name d) = some d := by cases d <;> rfl

def request (d : Direction) : Properties.Statement :=
  ⟨["String","prototype"],name d,none,true,false,true⟩

def method (d : Direction) : Properties.Method :=
  ⟨(request d).target,name d,name d,0⟩

def site (d : Direction) : StringMethodLoan.Site :=
  ⟨.string (Objects.Strings.LocaleCase.ascii (name d)),
    match d with | .lower => 23 | .upper => 24⟩

def Listed (d : Direction) : Prop :=
  Properties.lookup (Properties.standard "String") (request d) = some ⟨method d,.method⟩ ∧
  Properties.Site.descriptor ⟨method d,.method⟩ (site d).id = BoxedBrand.link (site d).id

theorem listed (d : Direction) : Listed d := by cases d <;> exact ⟨rfl,rfl⟩

def initial : World :=
  let props := [Direction.lower,.upper].map fun d => ((site d).key,BoxedBrand.link (site d).id)
  let start := StringScripts.initial.setNode origin (StringScripts.boxPrototype origin props)
  {start with nodes := start.nodes ++ [{},{}]}

theorem distinct : (site .lower).id ≠ (site .upper).id := by decide

theorem installed (d : Direction) :
    Listed d ∧ StringMethodLoan.Resolved (site d) initial (.object origin) initial := by
  refine ⟨listed _,StringMethodLoan.resolved ?_⟩
  cases d <;> rfl

end JsProof.Test262.StringLocale
