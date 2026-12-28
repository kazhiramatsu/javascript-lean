import Test262KeyIterationRun

/-! Array elisions each add one hole. A final comma after a present
element adds none. Object initializers contain only literal data. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.KeyIteration
open BoundInvocation (Input Reader)
open Values (Text Datum)

def scalar : Reader Datum
  | .minus :: .number n :: ts =>
    some (.number (if n == 0 then .negZero else .ofInt (-(n : Int))),ts)
  | ts => BoundInvocation.scalar ts

def label : Reader Text
  | .word name :: ts => some (Assignments.ascii name,ts)
  | .str k :: ts => some (k,ts)
  | .number n :: ts => some (NumberText.digits n,ts)
  | _ => none

def computed : Reader Text
  | .str k :: ts => some (k,ts)
  | .number n :: ts => some (NumberText.digits n,ts)
  | .minus :: .number n :: ts =>
    some ((if n == 0 then [] else [45]) ++ NumberText.digits n,ts)
  | _ => none

def elements : Nat → Reader (List (Option Datum))
  | _,.rb :: rest => some ([],rest)
  | 0,_ => none
  | n+1,.comma :: ts => do
    let (xs,rest) ← elements n ts
    return (none::xs,rest)
  | n+1,ts => do
    let (v,more) ← scalar ts
    match more with
    | .rb :: tail => return ([some v],tail)
    | .comma :: next =>
      let (xs,tail) ← elements n next
      return (some v::xs,tail)
    | _ => none

def fields : Nat → Reader (List (Text × Datum))
  | _,.rc :: rest => some ([],rest)
  | 0,_ => none
  | n+1,ts => do
    let (k,.colon :: next) ← label ts | none
    guard (safe k)
    let (v,more) ← scalar next
    match more with
    | .rc :: tail => return ([(k,v)],tail)
    | .comma :: xs =>
      let (ps,tail) ← fields n xs
      return ((k,v)::ps,tail)
    | _ => none

def seed : Reader Seed
  | .lc :: ts => do
    let (ps,.semi :: rest) ← fields 32 ts | none
    return (.record ps,rest)
  | .lb :: ts => do
    let (es,.semi :: rest) ← elements 64 ts | none
    return (.array es,rest)
  | .word "new" :: .word "String" :: .lp :: .str s :: .rp :: .semi :: ts =>
    some (.string s,ts)
  | .word "new" :: .word "Date" :: .lp :: .number 0 :: .rp :: .semi :: ts =>
    some (.date,ts)
  | .word "new" :: .word "Object" :: .lp :: .rp :: .semi :: ts =>
    some (.record [],ts)
  | _ => none

def declaration : Reader Setup
  | .word "function" :: .word x :: .lp :: .rp :: .lc :: .rc :: ts =>
    some (.declare x .fn,ts)
  | .word "var" :: .word fn :: .eq :: .word "function" :: .lp :: .rp :: .lc :: .rc :: .semi ::
    .word holder :: .dot :: .word "prototype" :: .eq :: .word parent :: .semi ::
    .word "var" :: .word x :: .eq :: .word "new" :: .word code :: .lp :: .rp :: .semi :: ts => do
    guard (fn == holder && fn == code && BoundInvocation.identifier parent)
    return (.declare x (.child fn parent),ts)
  | .word "var" :: .word x :: .eq :: ts => do
    let (value,rest) ← seed ts
    return (.declare x value,rest)
  | _ => none

theorem middle_hole :
    elements 3 [.number 1,.comma,.comma,.number 2,.comma,.rb] =
      some ([some (.number (.ofNat 1)),none,some (.number (.ofNat 2))],[]) := by rfl

end JsProof.Test262.KeyIteration
