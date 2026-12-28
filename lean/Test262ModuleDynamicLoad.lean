import Test262ModuleDynamicRead

/-!
A capability is rejected by an abrupt ToString, failed host lookup,
Module early error, failed link or abrupt evaluation. The evidence for a
failed link includes ResolveExport obligations. Evaluation requires
successful linking, an actual leaf and a trace leading to the thrown error.
This host only supplies unmodified JavaScript sources.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.ModuleDynamic
open Values

open Objects

inductive Cause where
  | conversion (message : Text)
  | unavailable
  | syntax
  | noSource
  | linking (status : Modules.Status)
  | evaluation (error : Runtime.Error)
  deriving Repr, DecidableEq

def Cause.name : Cause → Option String
  | .syntax | .noSource | .linking _ => some "SyntaxError"
  | .evaluation .typeError => some "TypeError"
  | .evaluation .uri => some "URIError"
  | _ => none

def Cause.reason : Cause → Async.Value
  | .conversion v => .scalar (.text v)
  | _ => .object 0

-- The unavailable path is a separate host premise. No failure to read
-- or check a dependency can produce an unavailable result.
structure Host where
  caller : String
  absent : Option String
  files : List Modules.File
  deriving Repr

def Host.valid (host : Host) (path : String) : Bool :=
  host.caller != path && Modules.distinct (host.caller :: host.files.map Modules.File.name) &&
    Modules.fileFormat path == some .javascript

def collision (path : String) : List Modules.File → Bool
  | [f] => decide (f.name = path) && Negative.ModuleErrors.rejects f.source
  | _ => false

theorem collision_reason {path files} (h : collision path files = true) :
    ∃ f, files = [f] ∧ f.name = path ∧ Negative.ModuleErrors.SyntaxError f.source := by
  cases files with
  | nil => contradiction
  | cons f fs =>
    cases fs with
    | cons => contradiction
    | nil =>
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨f,rfl,of_decide_eq_true a,Negative.ModuleErrors.rejects_sound b⟩

def singleThrow : List Modules.Action → Option Runtime.Error
  | [.raise e] => some e
  | _ => none

def throwsBuiltin (host : Host) (db : Modules.Table) (path : String) : Option Cause := do
  let m ← Modules.fetch db path
  let e ← singleThrow m.code
  guard (e == .typeError || e == .uri)
  let run ← Modules.importModule db host.caller { name := path }
  guard (decide (run.error = some e))
  return .evaluation e

def dependency (host : Host) (path : String) : Option Cause := do
  guard (host.valid path)
  if let some missing := host.absent then
    guard (host.files.isEmpty && decide (missing = path))
    return .unavailable
  if collision path host.files then return .syntax
  let db ← Modules.table host.files
  let status ← Modules.link db path
  if status.failure then return .linking status
  throwsBuiltin host db path

def rejection (host : Host) : Argument → Option Cause
  | .object v =>
    if host.absent.isNone && host.files.isEmpty then some (.conversion v) else none
  | .string path => dependency host path

inductive Rejects (host : Host) : Argument → Cause → Prop where
  | conversion : Rejects host (.object v) (.conversion v)
  | unavailable : host.valid path = true → host.absent = some path → host.files = [] →
      Rejects host (.string path) .unavailable
  | syntax : host.valid path = true → host.files = [f] → f.name = path →
      Negative.ModuleErrors.SyntaxError f.source → Rejects host (.string path) .syntax
  | linking : host.valid path = true → Modules.table host.files = some db →
      Modules.Links db path status → status.failure = true →
      Rejects host (.string path) (.linking status)
  | evaluation : host.valid path = true → Modules.table host.files = some db →
      Modules.Links db path .ready →
      Modules.leaf db { name := path } true = some ops →
      Modules.Executes (fun _ => none) ops run → run.error = some e →
      Rejects host (.string path) (.evaluation e)

end JsProof.Test262.ModuleDynamic
