# Named string receivers

The older `StringAccess` comparison reconstructs the receiver using
`this`. `JSourceNamedUse` also resolves a name on the global object.
The extra proof applies to the one StringExotic setup that writes a
field. It adds no files, modes or assertions to the coverage table.

`same_receiver` checks the complete list of lexer token kinds against
`Named.pattern`, including the spelling of all three occurrences of
the identifier, construction, member assignment, bracket access and
the assertion's numeric value. The optional choice of message text
has no effect on execution. The source-bound parser and assertion
check run independently. `named_receiver` uses `Named.script_alias`
to link those tokens to a `Named.Linked` witness in each mode.

The execution claim begins at String constructor dispatch. It then
installs a writable, enumerable, nonconfigurable global data property
pointing to that object through an actual DefineOwnProperty derivation.
This installation replaces declaration instantiation and assignment
of the initializer. There is no claim that the surrounding Script's
hoisting steps or the harness call were executed by JSCert.

From this state `Named.Box.follow` proves identifier resolution,
property assignment through both member and bracket syntax, then an
indexed read in the resulting state. The assignment has a concrete
successful derivation. Every resulting read from that state has the
specified value and state. The receiver agrees exactly with the one
in the independently checked boxed-receiver execution. The global
objects differ because of the installed alias. The connection to
Test262 uses both the Set and Get relations.

For a key missing on the fresh receiver in the admitted domain,
`Named.Box.assignment_iff` inverts an arbitrary attempted assignment
and proves that some outcome exists exactly when the spelling differs
from `2147483648`. `Named.exact` gives the same condition for the
combined trace. This cutoff belongs to the historical signed lookup.
`Named.cutoff` demonstrates a successful corrected write and read
where the named historical path has no derivation. The repair is
applied to the boxed-receiver execution only. `Named.flags` shows that
configurable and nonconfigurable aliases cannot describe the same
binding. `Named.excluded` checks reserved or pre-existing names.

Build `source_named.py modules` in order after `JSourceAccessUse`,
`JPreservationPropertyCurrent` and `JSiteDataAccessQuery`. Compile
`JSourceNamedAudit` and check the exact inventory with
`source_named.check(audit)`.
