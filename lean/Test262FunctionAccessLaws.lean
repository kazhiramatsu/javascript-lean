import Test262FunctionAccessSteps

/-!
Exact executions for every thrower identity assignment and both code modes. A valid query uses either the observed own-property operation or a parent walk, while all four bound-function probes act in order on the post-store of the previous operation.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.FunctionAccess
open Objects (Object Heap ObjectId Descriptor Key)
open GeneratorMeta (V num flag key str fn link hidden)
open Classes.Restricted (RestrictedKey)
open GeneratorMeta (repack unpack)


def observation : Query → V
  | .descriptor => .undef
  | .own => flag false
  | .chain => flag true

def calls (a : Layout) (k : Field) : Test → Log
  | .read => [readEvent a k]
  | .write n => [writeEvent a k (num n)]
  | .enumerate _ => []

def series (a : Layout) := [readEvent a .caller,writeEvent a .caller (.object 10),
  readEvent a .arguments,writeEvent a .arguments (.object 11)]

def outcome (a : Layout) : Program → V × Store
  | .exercise o k t => (.undef,realm a o.subject (calls a k t))
  | .inspect _ q => (observation q,realm a (.ordinary ""))
  | .newReceiver k n _ => (.undef,assigned a "foo" k [] (num n))
  | .bind => (.undef,realm a .bound (series a))

variable (a : Layout) (f : Subject) (k : Field) (log : Log)

theorem inspect_value (q : Query) :
    query (realm a f log) k q = some (observation q) := by
  cases f <;> cases k <;> cases q <;> rfl

theorem read_throws :
    readThrows (realm a f log) k = some (realm a f (log ++ [readEvent a k])) :=
  repack (Objects.get_iff.mp (getter a f k log)) rfl

theorem write_throws (x) :
    writeThrows (realm a f log) k x = some (realm a f (log ++ [writeEvent a k x])) :=
  repack (Objects.set_iff.mp (setter a f k log x)) rfl

theorem accessed (t) :
    exercise (realm a f) k t = some (realm a f (calls a k t)) := by
  cases t with
  | read => exact read_throws ..
  | write n => exact write_throws ..
  | enumerate body =>
    cases body <;> exact repack (empty_walk a f []) rfl

theorem all_four :
    testBound (realm a .bound) = some (realm a .bound (series a)) := by
  exact repack (inspect_value a .bound .caller [] .own) (repack (x := ()) rfl
    (repack (inspect_value a .bound .arguments [] .own) (repack (x := ()) rfl
      (repack (read_throws ..) (repack (write_throws ..) (repack (read_throws ..)
        (write_throws ..)))))))

theorem instance_read (x) :
    construct (realm a (.ordinary "foo")) k x = some (x,assigned a "foo" k [] x) := by
  obtain ⟨read,_,wrote,got,_⟩ := constructed a k [] "foo" x
  exact repack (Objects.get_iff.mp read)
    (repack (x := additional (.ordinary "foo")) rfl (repack (x := ()) rfl
      (repack (Objects.set_iff.mp wrote) (repack (Objects.get_iff.mp got) rfl))))

def check : Program → Bool
  | .newReceiver _ n e => Properties.same (num n) (num e)
  | _ => true

theorem execute_exact (p) :
    execute a p = if check p then some (outcome a p) else none := by
  cases p with
  | exercise o k t =>
    change (exercise _ _ _ >>= _) = some _
    exact repack (accessed a o.subject k t) rfl
  | inspect k q =>
    change (query _ _ _ >>= _) = some _
    exact repack (inspect_value a (.ordinary "") k [] q) rfl
  | newReceiver k n e =>
    unfold execute
    change (construct (realm a (.ordinary "foo")) k (num n) >>= _) = _
    rw [instance_read,check]
    cases same : Properties.same (num n) (num e) <;> simp only [Option.bind_eq_bind,
      Option.bind_some,guard,same,ite_true,ite_false,Bool.false_eq_true] <;> rfl
  | bind =>
    change (testBound _ >>= _) = some _
    exact repack (all_four a) rfl

theorem exact_iff {p result} :
    execute a p = some result ↔ check p = true ∧ result = outcome a p := by
  rw [execute_exact]
  cases check p with
  | false =>
    constructor
    · intro eq; cases eq
    · rintro ⟨eq,_⟩; cases eq
  | true =>
    constructor
    · intro eq; cases eq; exact ⟨rfl,rfl⟩
    · rintro ⟨_,rfl⟩; rfl

def Observed (strict : Bool) (p : Program) :=
  (p.needsStrict = true → strict = true) ∧
    ∀ layout, execute layout p = some (outcome layout p)

theorem check_iff {p mode strict} (allowed : admits mode p = true) (inMode : mode.includes strict = true) :
    check p = true ↔ Observed strict p :=
  ⟨fun ok => ⟨safe_mode allowed inMode,fun layout => (exact_iff layout).mpr ⟨ok,rfl⟩⟩,
    fun ok => ((exact_iff standard).mp (ok.2 standard)).1⟩

end JsProof.Test262.FunctionAccess
