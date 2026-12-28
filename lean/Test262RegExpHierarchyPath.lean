import Test262RegExpHierarchyRun

/-! Only fresh, simple variable names and ordinary probe properties
in a disjoint spelling range. Verify the identity of every repeated
reference. No unobserved assignment to a built-in name is admitted. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.RegExpHierarchy.Parser
open TypedArrayBrands (Tokens Reader)
open BigIntMethod.Parser (close)
open RegExpIdentity.Parser (localName)
open RegExpKind.Parser (family)

def name (used : List String) := localName ("Object" :: "RegExp" :: "TypeError" ::
  "Function" :: "Test262Error" :: "assert" :: "__proto__" :: used)

def done (ts : Tokens) := (close none ts).any List.isEmpty

def pieces (s : Values.Text) : Reader Values.Text
  | .sign false :: .text t :: tail => pieces (s ++ t) tail
  | ts => some (s,ts)

def tag (instanceMethod : Bool) (ts : Tokens) : Option Program := do
  let .comma :: .text s :: ts := ts | none
  let (result,tail) ← pieces s ts
  guard (done tail)
  return if instanceMethod then .instanceTag result else .protoTag result

def constructed (f : String) : Reader String
  | .word "var" :: .word x :: .gt :: .word "new" :: .word head :: ts => do
    guard (name [f] x && head == f)
    match ts with
    | .lp :: .rp :: .semi :: rest | .semi :: rest => some (x,rest)
    | _ => none
  | _ => none

def reference (variableName : Option String) : Reader Reference
  | .word "RegExp" :: .dot :: .word "prototype" :: ts => some (.originOf .regexp,ts)
  | .word "RegExp" :: ts => some (.global .regexp,ts)
  | .word ref :: ts => if variableName = some ref then some (.result,ts) else none
  | _ => none

def freshKey (s : String) :=
  let cs := bytes s
  (cs.take 5 == bytes "probe" || cs.take 9 == bytes "indicator") && Realm.scriptIdentifier s

def probe (ref : Option String) : Tokens → Option Program
  | .word f :: .dot :: .word "prototype" :: .dot :: .word prop :: .gt :: .decimal n :: .semi ::
      .word "assert" :: .dot :: .word "sameValue" :: .lp :: ts => do
    let holder ← family f
    guard (freshKey prop && n ≤ 255)
    let (target,.dot :: .word name :: .comma :: .decimal k :: rest) ← reference ref ts | none
    guard (prop = name && k ≤ 255 && done rest)
    return .inheritValue ⟨holder,target,prop,n,k⟩
  | _ => none

def assigned (x : String) : Tokens → Option Program
  | .word ref :: .dot :: .word "toString" :: .gt :: .word "Object" :: .dot ::
      .word "prototype" :: .dot :: .word "toString" :: .semi :: .word "assert" :: .dot ::
      .word "sameValue" :: .lp :: .word actual :: .dot :: .word "toString" :: .lp :: .rp :: ts =>
    if ref = x && actual = x then tag true ts else none
  | _ => none

end JsProof.Test262.RegExpHierarchy.Parser
