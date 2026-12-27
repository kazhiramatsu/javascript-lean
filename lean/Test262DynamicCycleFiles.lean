import Test262DynamicCycleAgain
import Test262DynamicErroredRead

/-!
Five complete module inputs. Read each expected edge from the source in order, including the back edge to B and the edge from X to A. Only a resolved zero may be awaited, and only B throws a fresh Error with the source string. The ordinary module linker must succeed at both dynamic entry points.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.DynamicCycle
open Values
open Modules (File)
open JsProof.Test262.Runtime (Tokens)
open ModuleAsync.Read (take)
open Objects.Assign (bind_some_iff)
open DynamicArgument (guard_ok)

abbrev Files := Table File

def edge (name : String) : Tokens → Option Tokens
  | ⟨.word "import",_⟩ :: ⟨.str path,_⟩ :: ⟨.semi,_⟩ :: ts => do
    guard (decide (Modules.Parse.ascii path = some name))
    pure ts
  | _ => none

def imports (fs : Files) : List Vertex → Tokens → Option Tokens
  | [],ts => some ts
  | v::vs,ts => edge (fs.get v).name ts >>= imports fs vs

inductive Reads (fs : Files) : List Vertex → Tokens → Tokens → Prop where
  | nil (ts) : Reads fs [] ts ts
  | cons {v vs ts more tail} : edge (fs.get v).name ts = some more →
    Reads fs vs more tail → Reads fs (v::vs) ts tail

theorem edges {fs vs ts tail} (ok : imports fs vs ts = some tail) :
    Reads fs vs ts tail := by
  induction vs generalizing ts with
  | nil => cases ok; exact .nil _
  | cons _ _ ih =>
    rw [imports] at ok
    obtain ⟨_,step,ok⟩ := bind_some_iff.mp ok
    exact .cons step (ih ok)

def pause (ts : Tokens) : Option Tokens :=
  take [.word "await",.word "Promise",.dot,.word "resolve",.lp,.number 0,.rp,.semi] ts

def rest : Action → Tokens → Option Text
  | .empty,[] => some []
  | .empty,_ => none
  | .wait,t => do
    let [] ← pause t | none
    pure []
  | .failAfterWait,t => pause t >>= DynamicErrored.throwing

def readModule (fs : Files) (v : Vertex) : Option Text := do
  let f := fs.get v
  guard (decide (Modules.fileFormat f.name = some .javascript))
  let ts ← Modules.tokenizeModule f.source
  let tail ← imports fs (plan.get v).requests ts
  rest (plan.get v).action tail

structure Source (fs : Files) (v : Vertex) (message : Text) : Prop where
  format : Modules.fileFormat (fs.get v).name = some .javascript
  tokens : ∃ ts tail, Runtime.Lex.Scanned false true (bytes (fs.get v).source) ts ∧
    Reads fs (plan.get v).requests ts tail ∧ rest (plan.get v).action tail = some message

theorem sourced {fs v text} (ok : readModule fs v = some text) : Source fs v text := by
  unfold readModule at ok
  dsimp only at ok
  obtain ⟨_,valid,ok⟩ := bind_some_iff.mp ok
  obtain ⟨ts,raw,ok⟩ := bind_some_iff.mp ok
  obtain ⟨tail,read,ok⟩ := bind_some_iff.mp ok
  exact ⟨of_decide_eq_true (guard_ok valid),ts,tail,Modules.tokenized raw,edges read,ok⟩

theorem Source.rejecting {fs msg} (h : Source fs .b msg) :
    ∃ ts tail body, Runtime.Lex.Scanned false true (bytes fs.b.source) ts ∧
      edge fs.c.name ts = some tail ∧ pause tail = some body ∧
      DynamicErrored.throwing body = some msg := by
  obtain ⟨ts,tail,scan,read,threw⟩ := h.tokens
  change Reads fs [.c] ts tail at read
  cases read with
  | cons one empty =>
    cases empty
    change (pause _ >>= DynamicErrored.throwing) = _ at threw
    obtain ⟨_,awaited,error⟩ := bind_some_iff.mp threw
    exact ⟨_,_,_,scan,one,awaited,error⟩

def vertices : List Vertex := [.entry,.b,.c,.a,.x]

def nameAt (fs : Files) (v : Vertex) : String := (fs.get v).name

def requests (fs : Files) (v : Vertex) : List Modules.Item :=
  (plan.get v).requests.map fun w => .request {name := nameAt fs w} .effect

def db (fs : Files) : Modules.Table :=
  vertices.map fun v => (nameAt fs v,.valid (Modules.record (requests fs v)))

def parseGraph (caller : String) (fs : Files) : Option Text := do
  guard (Modules.distinct (caller :: vertices.map (nameAt fs)))
  let [] ← readModule fs .entry | none
  let msg ← readModule fs .b
  let [] ← readModule fs .c | none
  let [] ← readModule fs .a | none
  let [] ← readModule fs .x | none
  guard (decide (Modules.link (db fs) fs.entry.name = some .ready))
  guard (decide (Modules.link (db fs) fs.c.name = some .ready))
  return msg

structure Linked (caller : String) (fs : Files) (msg : Text) : Prop where
  distinct : Modules.distinct (caller :: vertices.map (nameAt fs)) = true
  modules : ∀ v, Source fs v (if v = .b then msg else [])
  start : Modules.Links (db fs) fs.entry.name .ready
  later : Modules.Links (db fs) fs.c.name .ready

theorem linked {caller fs msg} (ok : parseGraph caller fs = some msg) :
    Linked caller fs msg := by
  unfold parseGraph at ok
  obtain ⟨_,valid,ok⟩ := bind_some_iff.mp ok
  obtain ⟨one,entry,ok⟩ := bind_some_iff.mp ok
  cases one with
  | cons => cases ok
  | nil =>
    obtain ⟨_,b,ok⟩ := bind_some_iff.mp ok
    obtain ⟨two,c,ok⟩ := bind_some_iff.mp ok
    cases two with
    | cons => cases ok
    | nil =>
      obtain ⟨three,a,ok⟩ := bind_some_iff.mp ok
      cases three with
      | cons => cases ok
      | nil =>
        obtain ⟨four,x,ok⟩ := bind_some_iff.mp ok
        cases four with
        | cons => cases ok
        | nil =>
          obtain ⟨_,first,ok⟩ := bind_some_iff.mp ok
          obtain ⟨_,next,ok⟩ := bind_some_iff.mp ok
          cases ok
          refine ⟨guard_ok valid,?_,Modules.link_sound (of_decide_eq_true (guard_ok first)),
            Modules.link_sound (of_decide_eq_true (guard_ok next))⟩
          intro v
          cases v with
          | entry => exact sourced entry
          | b => exact sourced b
          | c => exact sourced c
          | a => exact sourced a
          | x => exact sourced x

end JsProof.Test262.DynamicCycle
