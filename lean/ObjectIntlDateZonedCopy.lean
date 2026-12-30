import ObjectCopyData
import ObjectIntlOptions

/-!
Object rest binding after DateTimeFormat.resolvedOptions. The host projects default UTC, Gregorian, Latin digits and three numeric date components. First get timeZone, then exclude it before descriptor lookup. The source is unchanged and the result has ordinary fresh data properties.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.DateZoned
open Values (Text)
open Options (ascii field)

structure Snapshot where
  locale : Text
  year : Bool
  month : Bool
  day : Bool
  deriving Repr, Lean.ToExpr

def value (s : Text) := Value.primitive (.text s)
def width (n : Bool) := if n then ascii "2-digit" else ascii "numeric"
def utc := ascii "UTC"

abbrev Fields := List (String × Text)
def Snapshot.start (q : Snapshot) : Fields :=
  [("locale",q.locale),("calendar",ascii "gregory"),("numberingSystem",ascii "latn")]
def Snapshot.finish (q : Snapshot) : Fields :=
  [("year",width q.year),("month",width q.month),("day",width q.day)]
def Snapshot.all (q : Snapshot) := q.start ++ ("timeZone",utc)::q.finish
def Snapshot.rest (q : Snapshot) := q.start ++ q.finish

def record (rows : Fields) : Object :=
  {prototype := some 0, properties := rows.map (fun x => (field x.1,.fresh (value x.2)))}

def memory (q : Snapshot) (rows : Fields) : Heap Unit :=
  ⟨[{},record q.all,record rows],()⟩

def reads (x : String × Text) : List Assign.Event :=
  let key := field x.1
  let v := value x.2
  [.own 1 key (.normal (some (.fresh v))),.read 1 key (.normal v),.write 2 key v (.normal true)]

def snapshot (q : Snapshot) : Assign.Trace Unit Unit :=
  ⟨.normal (),memory q q.rest,.keys 1 (.normal (q.all.map (fun x => field x.1)))::q.rest.flatMap reads⟩

structure Taken (q : Snapshot) : Prop where
  zone : ∀ call, Get call (memory q []) 1 (field "timeZone") (.object 1) 3
    (.normal (value utc),memory q [])
  copies : ∀ call, Copy.Copies (Assign.ordinary call) (memory q []) 2 (.object 1)
    [field "timeZone"] (snapshot q)
  excluded : ∀ call, Get call (snapshot q).heap 2 (field "timeZone") (.object 2) 3
    (.normal .undef,(snapshot q).heap)

set_option maxHeartbeats 800000 in
theorem taken (q : Snapshot) : Taken q := by
  constructor
  · intro call
    apply get_iff.mpr
    rfl
  · intro call
    apply Copy.copies_iff.mp
    rfl
  · intro call
    apply get_iff.mpr
    rfl

end JsProof.Objects.Intl.DateZoned
