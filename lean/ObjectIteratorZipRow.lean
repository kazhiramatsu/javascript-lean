import ObjectIteratorZipProbe

/-!
Joint iteration draft §3, IteratorZip. A round is one next request.
The prefix stores values and columns in reverse order. The active list for
cleanup is in acquisition order. Each column has its own liveness bit even
for repeated occurrences of a single iterator.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

inductive Mode where
  | shortest
  | longest
  | strict
  deriving Repr, DecidableEq, Lean.ToExpr

structure Lane where
  record : Option Record
  padding : Value := .undef

structure Row where
  lanes : List Lane := []
  values : List Value := []

def Row.add (before : Row) (lane : Lane) (v : Value) : Row :=
  ⟨lane :: before.lanes, v :: before.values⟩

def Row.finish (before : Row) : Row := ⟨before.lanes.reverse,before.values.reverse⟩

def live (lanes : List Lane) : List Record := lanes.filterMap Lane.record

/-- The just exhausted or failing record is absent. Every successful
earlier record and all unvisited live records remain. -/
def others (before : Row) (after : List Lane) : List Record :=
  live before.lanes.reverse ++ live after

abbrev Result (S : Type) := Outcome S (Option Row)

def emit (before : Row) (h : Heap S) : Result S :=
  if (live before.lanes).isEmpty then (.normal none,h)
  else (.normal (some before.finish),h)

def scan (ops : Hooks S) (mode : Mode) : List Lane → Row → Heap S → Option (Result S)
  | [],before,h => some (emit before h)
  | ⟨none,pad⟩::rest,before,h =>
    if mode = .longest then scan ops mode rest (before.add ⟨none,pad⟩ pad) h
    else none
  | ⟨some r,pad⟩::rest,before,h => do
    let (m,t) ← step ops true r h
    match m with
    | .failed _ err => closeAll ops (others before rest) t (abrupt err)
    | .item v => scan ops mode rest (before.add ⟨some r,pad⟩ v) t
    | .exhausted =>
      match mode with
      | .shortest => closeAll ops (others before rest) t (.normal none)
      | .strict =>
        if before.lanes.isEmpty then probe ops (live rest) t
        else closeAll ops (others before rest) t .typeError
      | .longest =>
        if (others before rest).isEmpty then some (.normal none,t)
        else scan ops .longest rest (before.add ⟨none,pad⟩ pad) t

inductive Scanned (ops : Hooks S) : Mode → List Lane → Row → Heap S → Result S → Prop where
  | endOfRow : Scanned ops m [] before h (emit before h)
  | padding (rest : Scanned ops .longest rs (before.add ⟨none,pad⟩ pad) h out) :
      Scanned ops .longest (⟨none,pad⟩::rs) before h out
  | item (next : Moved ops true r h (.item v,t))
      (rest : Scanned ops mode rs (before.add ⟨some r,pad⟩ v) t out) :
      Scanned ops mode (⟨some r,pad⟩::rs) before h out
  | failed (next : Moved ops true r h (.failed loc err,t))
      (closed : Unwound ops t (abrupt err) (others before rs) out) :
      Scanned ops mode (⟨some r,pad⟩::rs) before h out
  | shortest (next : Moved ops true r h (.exhausted,t))
      (closed : Unwound ops t (.normal none) (others before rs) out) :
      Scanned ops .shortest (⟨some r,pad⟩::rs) before h out
  | strictHead (next : Moved ops true r h (.exhausted,t))
      (first : before.lanes.isEmpty = true)
      (rest : Probed ops (live rs) t out) :
      Scanned ops .strict (⟨some r,pad⟩::rs) before h out
  | strictTail (next : Moved ops true r h (.exhausted,t))
      (later : before.lanes.isEmpty = false)
      (closed : Unwound ops t .typeError (others before rs) out) :
      Scanned ops .strict (⟨some r,pad⟩::rs) before h out
  | last (next : Moved ops true r h (.exhausted,t))
      (stop : (others before rs).isEmpty = true) :
      Scanned ops .longest (⟨some r,pad⟩::rs) before h (.normal none,t)
  | longest (next : Moved ops true r h (.exhausted,t))
      (more : (others before rs).isEmpty = false)
      (rest : Scanned ops .longest rs (before.add ⟨none,pad⟩ pad) t out) :
      Scanned ops .longest (⟨some r,pad⟩::rs) before h out

end JsProof.Objects.Iteration.Zip
