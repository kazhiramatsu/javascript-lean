import FlowDataViewConversionPrepare

/-!
The canonical write changes the store before readback. An early return from
a caught BigInt conversion error cannot write a partial result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewConversionComposition
open Objects Objects.DataViews DataViewConversion Flow.Linear
open ByteConversions (Table Column atIndex)
open Values (Datum)
open DataViewFlow (Trace)
variable {p : DataViewConversion.Program} {s : Site} {t : Table} {xs : Column} {x y : Datum}
    {i : Nat} {mem next final : Bytes} {v : Objects.Value}


def put (p : DataViewConversion.Program) (s : Site) (v : Objects.Value) (y : Datum) :
    Code Bytes Unit :=
  (address p s (some v)).bind fun writer =>
    fetch writer.update fun w =>
      (modify (w.span.write w.word)).bind fun _ =>
        (readAddress p s).bind fun reader =>
          .read fun after =>
            let got := p.mode.format.decode (reader.span.read after)
            insist (Properties.same got (.primitive y) && p.returnedUndefined) (.done ())

theorem put_eq (ok : Prepared p s) (v : Objects.Value) (y : Datum) (mem : Bytes) :
    store (put p s v y) mem = commit p s v y mem := by
  rw [put,store_continue (address_eq ok _),commit]
  apply store_lookup
  intro w
  rw [store_prefix (modify_eq _ _),store_continue (read_eq ok),store_read,store_test]
  rfl

def step (p : DataViewConversion.Program) (s : Site) (t : Table) (i : Nat) (x : Datum) :
    Code Bytes Unit :=
  match p.mode with
  | .numeric f =>
    fetch (atIndex (t.expected f) i) fun expected =>
      fetch (ByteConversions.number x) fun n => put p s (ByteConversions.input f n) expected
  | .big missing fractional =>
    fetch (ByteConversions.cast x) fun reply =>
      match reply with
      | .error .typeError => insist missing (.done ())
      | .error .rangeError => insist fractional (.done ())
      | .ok n => put p s (.primitive (.big n)) (.big n)
      | .error (.thrown _) => .blocked "unexpected exception from BigInt"

theorem step_eq (ok : Prepared p s) :
    store (step p s t i x) mem = body p s t i x mem := by
  rw [step,body]
  cases p.mode with
  | numeric f =>
    apply store_lookup
    intro y
    apply store_lookup
    intro n
    exact put_eq ok _ _ _
  | big missing fractional =>
    apply store_lookup
    intro r
    cases r with
    | ok z => exact put_eq ok _ _ _
    | error err =>
      cases err with
      | typeError => cases missing <;> rfl
      | rangeError => cases fractional <;> rfl
      | thrown => rfl

theorem step_iff (ok : Prepared p s) :
    Trace (step p s t i x) mem () next ↔ body p s t i x mem = some next := by
  rw [Trace,store_trace,step_eq ok]

theorem caught (mode : p.mode = .big true true)
    (failed : ByteConversions.cast x = some (.error .typeError) ∨
      ByteConversions.cast x = some (.error .rangeError)) :
    Trace (step p s t i x) mem () next ↔ mem = next := by
  rw [Trace,store_trace,step,mode]
  rcases failed with err|err <;> rw [err] <;>
    exact Option.some.injEq _ _ |>.to_iff

end JsProof.Test262.DataViewConversionComposition
