import Test262FunctionBuiltinPrototype
import Test262AnnexMethods

/-! Classify remotely supplied callable slots by independent built-in
catalogues. Annex B, later additions and the optional Node extension are
kept distinct. In particular no own "prototype" test licenses new. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionBuiltinConstruct
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open JsProof.Test262.Properties (Method Table intrinsicArity standard)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open Values (Number)
open FunctionBuiltinPrototype (Tag constructors Visits visits globals functionPrototype)

inductive Owner where
  | json | math | proxy
  | constructor (t : Tag)
  | prototype (t : Tag)
  deriving Repr

def Owner.root : Owner → String
  | .json => "JSON"
  | .math => "Math"
  | .proxy => "Proxy"
  | .constructor t | .prototype t => t.name

def Owner.rest : Owner → List String
  | .prototype _ => ["prototype"]
  | _ => []

def Owner.path (r : Owner) (label : String) : Constructors.Path :=
  ⟨r.root,r.rest ++ [label]⟩

def legacy : String → Table
  | "Object" =>
    let p := ["Object","prototype"]
    [⟨p,"__defineGetter__","__defineGetter__",2⟩,
     ⟨p,"__defineSetter__","__defineSetter__",2⟩,
     ⟨p,"__lookupGetter__","__lookupGetter__",1⟩,
     ⟨p,"__lookupSetter__","__lookupSetter__",1⟩]
  | "RegExp" => [⟨["RegExp","prototype"],"compile","compile",2⟩]
  | root => AnnexMethods.library root

def extra26 (root : String) :=
  MethodExtensions.edition26.filter fun m => decide (m.owner.head? = some root)

def stackTrace : Method := ⟨["Error"],"captureStackTrace","captureStackTrace",2⟩

def catalog (node : Bool) (root : String) : Table :=
  match root with
  | "globalThis" => globals
  | "Function" => functionPrototype :: standard "Function"
  | r => standard r ++ legacy r ++ extra26 r ++
      (if node ∧ r = "Error" then [stackTrace] else [])

def Known (node : Bool) (p : Constructors.Path) (m : Method) :=
  Constructors.Binds (catalog node p.root) p.names m

theorem unique {n p m m'} (a : Known n p m) (b : Known n p m') : m = m' :=
  Constructors.Binds.unique a b

theorem extension : Known true ⟨"Error",["captureStackTrace"]⟩ stackTrace := rfl

theorem extension_absent :
    Constructors.lookup (catalog false "Error") ["Error","captureStackTrace"] = none := rfl

theorem prototype_known (n : Bool) :
    Known n ⟨"Function",["prototype"]⟩ functionPrototype := rfl

end JsProof.Test262.FunctionBuiltinConstruct
