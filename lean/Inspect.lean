import Protocol

/- Untrusted search. A finite run can suggest a witness or a nonempty
   domain. It can never authorize a "proved" or "refuted" report. -/
open JsProof
open Lean (Json toJson)

/- Shared with the linked reader. Only entering a function records an
   invocation. The tracker retains the location across argument evaluation
   without adding a source position to the machine or to any ticket. -/
namespace JsProof.Linked.Location

set_option backward.match.sparseCases false

structure Hop where
  caller : String
  target : String
  offset : Nat

structure Site where
  caller : String
  offset : Nat
  parents : List Hop

def Site.ancestors (place : Site) : List String := place.parents.map Hop.caller

def Site.frames (place : Site) (target : String) : List Hop :=
  place.parents ++ [⟨place.caller,target,place.offset⟩]

structure Mark where
  target : String
  offset : Nat
  depth : Nat

structure Tracker where
  origin : String
  -- Both lists have the innermost frame first. Depth is the number of
  -- continuations below the call, excluding its own argument frame.
  active : List (Hop × Nat)
  pending : List Mark

def Tracker.start (origin : String) : Tracker := ⟨origin,[],[]⟩

def current (origin : String) : List (Hop × Nat) → String
  | [] => origin
  | (hop,_) :: _ => hop.target

def prepare (m : Tracker) : State → Tracker
  | .eval _ (.call name i _) k _ => {m with pending := ⟨name,i,k.length⟩ :: m.pending}
  | .eval .. => m
  | .resume out k _ =>
    -- Several tail callers can finish at this same continuation depth.
    let active := m.active.dropWhile (·.2 == k.length)
    match out, k with
    | .rangeError, .arg .. :: _ => {m with active, pending := m.pending.tail}
    | _, _ => {m with active}

/-- Obtain actual arguments from the next history. An argument expression
    may have called other functions or aborted before reaching this point. -/
def entry : State → State → Option (Invocation × Nat)
  | .eval _ (.call _ _ []) k _, t
  | .resume (.ret _) (.arg _ _ [] _ :: k) _, t =>
    t.history.head?.map (fun c => (c,k.length))
  | _, _ => none

def scan (p : Program) (target : String) (actual : Args) : Nat → State → Tracker → Option Site
  | 0, _, _ => none
  | n+1, s, m =>
    match tick p s with
    | none => none
    | some t =>
      let ready := prepare m s
      match entry s t with
      | none => scan p target actual n t ready
      | some (call,depth) =>
        match ready.pending with
        | [] => none
        | mark :: rest =>
          if ¬ (mark.depth = depth ∧ mark.target = call.name) then none
          else
            let caller := current ready.origin ready.active
            if call.name = target ∧ call.args = actual then
              some ⟨caller,mark.offset,(ready.active.map Prod.fst).reverse⟩
            else
              let hop : Hop := ⟨caller,call.name,mark.offset⟩
              scan p target actual n t {ready with active := (hop,depth) :: ready.active, pending := rest}

def Hop.json (hop : Hop) : Json := Json.mkObj [
  ("caller",.str hop.caller), ("target",.str hop.target), ("offset",toJson hop.offset)]

def Site.json (place : Site) (target : String) : Json := Json.mkObj [
  ("caller",.str place.caller), ("target",.str target), ("offset",toJson place.offset),
  ("stack",toJson (place.ancestors ++ [place.caller])),
  ("frames",toJson ((place.frames target).map Hop.json))]

end JsProof.Linked.Location

namespace Search

def constants : Formula → List Int
  | .lit (.big i) => [i]
  | .ne a b | .truncDiv a b | .add a b | .sub a b | .mul a b =>
    constants a ++ constants b
  | .ite p a b => constants p ++ constants a ++ constants b
  | .lit (.boolean _) | .arg _ => []

private def values (extra : List Int) : Kind → List Value
  | .bigint => (([0, 1, -1, 2, -2, 3, -3] ++ extra).eraseDups.take 16).map Value.big
  | .boolean => [.boolean false, .boolean true]

def inputs (extra : List Int) : List Kind → List Args
  | [] => [[]]
  | k :: ks =>
    let rest := inputs extra ks
    ((values extra k).flatMap fun v => rest.map (v :: ·)).take 512

-- An upper bound hint for kernel reduction. Overestimates short circuits
-- and the shorter arm of a conditional. The proof must check the bound.
private def cost (bounds : List (String × Nat)) (limit : Nat) : Nat → Expr → Nat
  | 0, _ => limit
  | _+1, .lit _ | _+1, .var .. => 1
  | n+1, .neg a => 2 + cost bounds limit n a
  | n+1, .bin _ a b => 3 + cost bounds limit n a + cost bounds limit n b
  | n+1, .cond c a b => 2 + cost bounds limit n c +
    max (cost bounds limit n a) (cost bounds limit n b)
  | n+1, .bind _ _ a b => 2 + cost bounds limit n a + cost bounds limit n b
  | n+1, .call name _ args =>
    1 + (args.map fun a => 1 + cost bounds limit n a).sum + (bounds.lookup name).getD limit

-- Propagate bounds along the DAG without expanding repeated callees.
def stepBounds (p : Program) (limit : Nat) : List (String × Nat) := Id.run do
  let mut bounds := []
  for _ in [:p.length] do
    let next := p.map fun f => (f.name, min limit (cost bounds limit 256 f.body))
    if next == bounds then break
    bounds := next
  return bounds

private def emptyPre : Formula → Bool
  | .lit (.boolean false) => true
  | .ne (.arg i) (.arg j) => i == j
  | .ne (.lit a) (.lit b) => a.eqv b
  | _ => false

private def callOK (p : Program) (c : Invocation) : Bool :=
  match lookup p c.name with
  | none => false
  | some f => c.args.map Value.kind == f.domain && condition f c.args == some true

-- Keep the precise failing sample until we know whether a display site
-- was requested. A failed search is still an error, never a refutation.
private abbrev Failure := Diagnostic × Option (Args × Invocation)

private def failAt (code message : String) (pos : Nat)
    (visit : Option (Args × Invocation) := none) : Except Failure α :=
  .error ({code, message, offset := some pos},visit)

private def search (p : Program) (bound : Nat) (f : JsProof.Function) : Except Failure Ticket := do
  if f.domain.length > 4 then failAt "proof-limit" "too many parameters" f.offset
  let mut sample := none
  let mut counter := none
  for args in inputs (constants f.pre) f.domain do
    let some pre := condition f args | failAt "undefined-pre" f.name f.offset
    if !pre then continue
    if sample.isNone then sample := some args
    let some wanted := expected f args | failAt "undefined-post" f.name f.offset
    match run p bound (start f args) with
    | .stuck => failAt "internal-stuck" f.name f.offset
    | .exhausted => failAt "budget-exhausted" f.name f.offset
    | .done actual calls =>
      if let some bad := calls.reverse.find? (fun c => !callOK p c) then
        failAt "call-precondition" (f.name ++ " -> " ++ bad.name) f.offset (some (args,bad))
      if wanted != actual && counter.isNone then counter := some (args, actual)
  let some sat := sample | do
    if emptyPre f.pre then failAt "empty-precondition" f.name f.offset
    failAt "no-pre-witness" f.name f.offset
  let (ws, answer) := match counter with
    | none => (sat, Answer.proved)
    | some (vs, c) => (vs, Answer.refuted c)
  return ⟨f.name, f.offset, f.exported, ws, bound, answer⟩

def propose (p : Program) (bound : Nat) (f : JsProof.Function) : Result Ticket :=
  match search p bound f with
  | .ok ticket => .ok ticket
  | .error (d,_) => .error d

private def describe (p : Program) (bound : Nat) (f : JsProof.Function) : Failure → Json
  | (d,none) => d.json
  | (d,some (args,bad)) =>
    -- Replay exactly this run, including skipped branches and all nested
    -- arguments. Do not replace the declaration offset on the diagnostic.
    match Linked.Location.scan p bad.name bad.args bound (start f args) (.start f.name) with
    | none => d.json
    | some site => d.json.setObjVal! "site" (site.json bad.name)

def inspect (file src spec : String) (budget : Nat) : Json :=
  match Source.parseAll src with
  | .error d => Json.mkObj [("error", d.json), ("declarations", .null)]
  | .ok ds =>
    let names := toJson (ds.map fun d => Json.mkObj [("name", .str d.name), ("offset", toJson d.offset),
      ("exported", .bool d.exported)])
    match frontend file src spec with
    | .error d => Json.mkObj [("error", d.json), ("declarations", names)]
    | .ok p =>
      let bounds := stepBounds p budget
      let proposals := p.map fun f =>
        let bound := (bounds.lookup f.name).getD budget
        match search p bound f with
        | .ok t => Json.mkObj [("ticket", t.json)]
        | .error failure => Json.mkObj [("error", describe p bound f failure)]
      Json.mkObj [("declarations", toJson (p.map JsProof.Function.json)), ("proposals", toJson proposals)]

end Search

def main (args : List String) : IO Unit := do
  let [n] := args | throw (IO.userError "expected budget")
  let some fuel := n.toNat? | throw (IO.userError "invalid budget")
  let (file, src, spec) ← readInputs
  IO.println (Search.inspect file src spec fuel).compress
