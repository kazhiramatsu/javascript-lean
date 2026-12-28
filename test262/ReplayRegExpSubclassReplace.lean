import ReplayBasis
import Test262RegExpSubclassReplace

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.RegExpSubclassReplace.Phases
open Objects
open Values (Text)
open RegExpSubclass (Scene Row Frame)
open RegExpSubclass.ForOf (Event run)
open RegExpSubclass.ForOf.Cuts (Delta checkpoint Step)
open RegExpTemplate (text)

abbrev Tag := Text × Nat

structure Request where
  ident : ObjectId
  flags : Text
  code : RegExpGlobalNamed.Program
  index : Nat
  row : Row
  tag : Tag
  deriving Lean.ToExpr

def Request.frame (r : Request) : Frame := ⟨r.ident,r.flags,r.code⟩

abbrev Start := Scene × Option Request
abbrev Result := Scene × Option (Request × Text)

-- Every cut contains the entire live heap and the cursor of the outer loop.
-- In particular, the inherited replacement sees the exact derived instance.
def prepare (w : Scene) (xs : List (Event Tag)) : Option Start := do
  match xs with
  | .item nested tag r :: _ =>
    let (i,t) ← RegExpSubclass.pull w
    let h ← RegExpSubclass.unpack nested r t.heap i
    if RegExpSubclass.valid r w.cursor.index then
      let (x,u) ← RegExpSubclass.create r.pattern r.flags h
      return ({t with heap := u},some ⟨x.id,x.originalFlags,x.pattern,w.cursor.index,r,tag⟩)
    else none
  | _ => return (← run call w (xs.take 1),none)

def replace : Start → Option Result
  | (t,none) => some (t,none)
  | (t,some r) => do
    let (v,h) ← RegExpSubclass.invoke (methods r.tag.1) r.frame
      (text r.row.subject) (text r.row.replacement) (RegExpSubclass.reset t.heap)
    return ({t with heap := h},some (r,v))

def inspect : Result → Option Scene
  | (t,none) => some t
  | (t,some (r,v)) => do
    let msg ← RegExpSubclass.caption r.index r.row false
    if Strings.allowed msg && decide (t.heap.extra.ticks.length = r.tag.2 ∧ v = r.row.expected) then
      return t
    none

variable {w t : Scene} {a : Start} {b : Result} {xs : List (Event Tag)}

theorem skipped (first : (do return (← run call w (xs.take 1),none)) = some a)
    (second : replace a = some b) (last : inspect b = some t) :
    run call w (xs.take 1) = some t := by
  obtain ⟨u,ran,ok⟩ := Assign.bind_some_iff.mp first
  cases ok
  cases second
  cases last
  exact ran

theorem connected (first : prepare w xs = some a)
    (second : replace a = some b) (last : inspect b = some t) :
    run call w (xs.take 1) = some t := by
  cases xs with
  | nil => exact skipped first second last
  | cons e es =>
    cases e with
    | enter | finish => exact skipped first second last
    | item nested tag r =>
      rw [prepare] at first
      obtain ⟨⟨_,_⟩,pulled,rest⟩ := Assign.bind_some_iff.mp first
      obtain ⟨_,bound,rest⟩ := Assign.bind_some_iff.mp rest
      dsimp only at rest
      split at rest
      next good =>
        obtain ⟨⟨x,u⟩,fresh,ok⟩ := Assign.bind_some_iff.mp rest
        cases ok
        rw [replace] at second
        obtain ⟨⟨v,h⟩,sent,ok⟩ := Assign.bind_some_iff.mp second
        cases ok
        rw [inspect] at last
        obtain ⟨msg,content,ok⟩ := Assign.bind_some_iff.mp last
        dsimp only [Request.frame] at sent content ok
        rw [List.take_succ_cons,List.take_zero,run,RegExpSubclass.ForOf.next,pulled]
        dsimp only [bind,Option.bind]
        rw [bound]
        dsimp only [bind,Option.bind]
        rw [call,ite_eq_left good,fresh]
        dsimp only [bind,Option.bind]
        rw [sent]
        dsimp only [bind,Option.bind]
        rw [content]
        dsimp only [bind,Option.bind]
        split at ok
        next cond =>
          cases ok
          rw [ite_eq_left cond]
          rfl
        next => cases ok
      next => cases rest

structure Mark where
  entered : Delta
  request : Option Request
  after : Delta
  result : Option (Request × Text)
  deriving Lean.ToExpr

def append (s : Scene) (d : Delta) : Scene :=
  ⟨⟨s.heap.nodes ++ d.nodes,d.extra⟩,d.source,d.kind,d.index⟩

def input (s : Scene) (ms : List Mark) (n : Nat) : Start :=
  match ms.drop n with
  | [] => (s,none)
  | m :: _ => (append s m.entered,m.request)

def reply (s : Scene) (ms : List Mark) (n : Nat) : Result :=
  match ms.drop n with
  | [] => (s,none)
  | m :: _ => (append s m.after,m.result)

theorem staged {p : Program} {ds : List Delta} {n : Nat} (ms : List Mark)
    (first : prepare (checkpoint ds n) ((plan p).drop n) = some (input (checkpoint ds n) ms n))
    (second : replace (input (checkpoint ds n) ms n) = some (reply (checkpoint ds n) ms n))
    (last : inspect (reply (checkpoint ds n) ms n) = some (checkpoint ds (n+1))) :
    Step call (plan p) ds n :=
  connected first second last

end JsProof.Test262.RegExpSubclassReplace.Phases

open JsProof.Test262 JsProof.Values

elab "regExpSubclassReplaceSnapshot%" filename:str : term => do
  let body ← IO.FS.readFile filename.getString
  let mut chunks : Array String := #[]
  let mut pending := ""
  let mut first := true
  for line in body.splitOn "\n" do
    if pending.utf8ByteSize >= 340 && [";",",","}"].any (fun k => pending.endsWith k || pending.endsWith (k ++ "\r")) then
      chunks := chunks.push pending
      pending := ""
    pending := pending ++ (if first then "" else "\n") ++ line
    first := false
  chunks := chunks.push pending
  if chunks.size > 16 then throwError "too many subclass segments"
  let mut offset := 0
  let mut pieces : Array RegExpSubclass.Slices.Slice := #[]
  for i in [:16] do
    let s := chunks[i]?.getD ""
    let width := s.utf8ByteSize
    let some ts := RegExpSubclass.Slices.scanAt offset width s |
      throwError "unsupported RegExp subclass token"
    pieces := pieces.push ⟨s,offset,width,ts⟩
    offset := offset + width
  let some program := RegExpSubclassReplace.parse (RegExpSubclass.Slices.tokens pieces.toList) |
    throwError "unsupported RegExp subclass script"
  let events := RegExpSubclassReplace.plan program
  if events.length > 26 then throwError "too many subclass steps"
  let mut cursor := RegExpSubclass.ForOf.initial
  let mut deltas : Array RegExpSubclass.ForOf.Cuts.Delta := #[]
  let mut marks : Array RegExpSubclassReplace.Phases.Mark := #[]
  for j in [:26] do
    let some a := RegExpSubclassReplace.Phases.prepare cursor (events.drop j) |
      throwError "failed subclass construction"
    let some b := RegExpSubclassReplace.Phases.replace a |
      throwError "failed subclass invocation"
    let some next := RegExpSubclassReplace.Phases.inspect b |
      throwError "failed subclass observation"
    marks := marks.push ⟨RegExpSubclass.ForOf.Cuts.delta cursor a.1,a.2,
      RegExpSubclass.ForOf.Cuts.delta cursor b.1,b.2⟩
    deltas := deltas.push (RegExpSubclass.ForOf.Cuts.delta cursor next)
    cursor := next
  return Lean.ShareCommon.shareCommon (Lean.toExpr (pieces.toList,program,deltas.toList,marks.toList))
