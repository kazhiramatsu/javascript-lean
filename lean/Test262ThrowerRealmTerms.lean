import Test262ThrowerRealmRun

set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.ThrowerRealm
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open PrototypeGlobals (finish)
open Values (Text)

abbrev lexAll := ThrowerIntrinsic.lexAll

structure Frames where
  here : String
  guest1 : String
  guest2 : String

def Frames.resolve (xs : Frames) (x : String) : Option Frame := do
  if xs.here == x then return .current
  if xs.guest1 == x then return .first
  guard (xs.guest2 == x)
  return .second

def dynamic (portal : String) : Reader (String × Text)
  | .word "var" :: .word x :: .eq :: .lp :: .word "new" :: .word y :: .dot ::
    .word "Function" :: .lp :: .str body :: .rp :: .rp :: .lp :: .rp :: .semi :: ts => do
    guard (portal == y && compatible body)
    return ((x,body),ts)
  | _ => none

def descriptor (xs : Frames) : Reader (String × Reference)
  | .word "var" :: .word x :: .eq :: .word "Object" :: .dot ::
    .word "getOwnPropertyDescriptor" :: .lp :: .word frame :: .comma :: .str k ::
    .rp :: .dot :: .word field :: .semi :: ts => do
    guard (k == Assignments.ascii "callee")
    let f ← xs.resolve frame
    match field with
    | "get" => return ((x,⟨f,.getter⟩),ts)
    | "set" => return ((x,⟨f,.setter⟩),ts)
    | _ => none
  | _ => none

abbrev Bindings := List (String × Reference)

def lookupRef (x : String) : Bindings → Option Reference
  | [] => none
  | (y,ref)::rest => if x == y then some ref else lookupRef x rest

def expected (portal : String) : Reader Home
  | .word "TypeError" :: .comma :: ts => some (.main,ts)
  | .word y :: .dot :: .word "TypeError" :: .comma :: ts => do
    guard (portal == y)
    return (.guest,ts)
  | _ => none

def assertion (portal : String) (env : Bindings) : Reader Claim
  | .word "assert" :: .dot :: .word "throws" :: .lp :: ts => do
    let (w,.word "function" :: .lp :: .rp :: .lc :: .word x ::
      .lp :: .rp :: .semi :: .rc :: rest) ← expected portal ts | none
    return (.throws (← lookupRef x env) w,← finish rest)
  | .word "assert" :: .dot :: .word method :: .lp ::
    .word x :: .comma :: .word y :: ts => do
    guard (method == "sameValue" || method == "notSameValue")
    return (.same (← lookupRef x env) (← lookupRef y env) (method == "sameValue"),← finish ts)
  | _ => none

def assertions (portal : String) (env : Bindings) : Nat → Input → Option (List Claim)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (a,tail) ← assertion portal env ts
    return a :: (← assertions portal env n tail)

end JsProof.Test262.ThrowerRealm
