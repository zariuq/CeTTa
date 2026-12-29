#ifndef CETTA_ABT_H
#define CETTA_ABT_H

#include "atom.h"

/* Canonical object binders are ordinary atoms.  A signature entry says how
   many binders each constructor field crosses.  This is deliberately separate
   from VarId/Bindings, which continue to own matching metavariables.

   Under a memory limit (native_memory.h) an operation can lack memory.  It
   then returns NULL or false, as for input that it rejects.
   cetta_native_memory_failed() tells the two apart, and once it holds, no
   result counts.

   Entries of the fixed kind give each field a fixed binder count and are
   used by the canonical (idx k) operations.  Entries of the telescope and
   pattern kinds declare binders whose names occur in the term itself; they
   are used by the named operations below. */
typedef enum {
    ABT_ENTRY_FIXED = 0,
    ABT_ENTRY_TELESCOPE = 1,
    ABT_ENTRY_PATTERN = 2,
} AbtEntryKind;

/* Argument `position` of each element of the list field `field`. */
typedef struct {
    uint32_t field;
    uint32_t position;
} AbtEachScope;

typedef struct {
    SymbolId head;
    uint32_t arity;
    uint32_t *depths;
    AbtEntryKind kind;
    /* Head atoms before the fields; NULL for a single symbol head. */
    Atom **prefix;
    uint32_t prefix_len;
    /* Telescope: the list field of declarations.  Pattern: the field whose
       names are bound. */
    uint32_t binder_field;
    /* Telescope declared (In field k): the declarations are element k of the
       field's value; UINT32_MAX when they are the value itself. */
    uint32_t binder_within;
    /* Per field: inside the binder's scope. */
    bool *scoped;
    AbtEachScope *each;
    uint32_t each_len;
    /* Telescope declarations of the form (ANNOTATION-HEAD ... NAME ...
       ANNOTATION ...); any other declaration is the name itself. */
    Atom **annotation_prefix;
    uint32_t annotation_prefix_len;
    uint32_t annotation_name;
    uint32_t annotation_body;
} AbtSignatureEntry;

/* Which atoms are variable names of the object language. */
typedef enum {
    ABT_NAME_FORM,
    ABT_NAME_SYMBOL_INITIAL,
    ABT_NAME_SYMBOL_PREFIX,
    ABT_NAME_STRING_INITIAL,
    ABT_NAME_LOGICAL_VARIABLE,
} AbtNameClassKind;

typedef struct {
    AbtNameClassKind kind;
    /* ABT_NAME_FORM: an expression of these head atoms and one string. */
    Atom **prefix;
    uint32_t prefix_len;
    /* ABT_NAME_SYMBOL_INITIAL, ABT_NAME_STRING_INITIAL: first byte within
       [low, high]. */
    unsigned char low;
    unsigned char high;
    /* ABT_NAME_SYMBOL_PREFIX: spelling starts with text and is longer. */
    const char *text;
    uint32_t text_len;
} AbtNameClass;

typedef struct {
    AbtSignatureEntry *entries;
    uint32_t len;
    uint32_t cap;
    /* Number of telescope and pattern entries.  The canonical operations
       are defined only for signatures without them. */
    uint32_t in_term_binders;
    AbtNameClass *names;
    uint32_t names_len;
    uint32_t names_cap;
} AbtSignature;

void abt_signature_init(AbtSignature *signature);
void abt_signature_free(AbtSignature *signature);

/* The canonical declared-scope reading used by named alpha equality, with
 * an explicit newest-first ambient frame. Leaves free names unresolved. */
Atom *abt_contextual_canonical(const AbtSignature *signature, Arena *arena,
                               Atom *context, Atom *term);
/* A fixed entry: field i of `head` applied to `arity` fields crosses
   depths[i] binders.  Refuses a head and arity already declared. */
bool abt_signature_add_fixed(AbtSignature *signature, SymbolId head,
                             uint32_t arity, const uint32_t *depths);

/* Decode the importable abt-default-signatures equation compiled from
   lib/abt_default_signatures.metta.  The returned atom belongs to arena.
   Add-defaults admits the equation's AbtSignatures right-hand side through the
   ordinary declaration parser; there is no second native declaration table. */
Atom *abt_default_signature_set(Arena *arena);
bool abt_signature_add_defaults(AbtSignature *signature, Arena *arena);

/* Admit package data of the form

     (AbtSignature Head (Fields field0 ... fieldN) BindDecl)

   where BindDecl is Bind0, (Bind1 field), (BindPi domain codomain), or
   (BindFields (BCons (BField field depth) ... BNil)).

   Fields are structural atoms, not merely symbols.  Hand-authored packages can
   use names such as body and codomain, while generated clients can use faithful
   source positions such as (Hole 0) without inventing semantic names.

   A signature set is (AbtSignatures declaration ...).  Duplicate heads at the
   same arity, structurally duplicate fields, missing BindFields entries, bad
   depths, and undeclared fields fail closed. */
bool abt_signature_add_decl(AbtSignature *signature, Atom *declaration);
bool abt_signature_add_set(AbtSignature *signature, Atom *set);

/* Fixed-kind entries only. */
const AbtSignatureEntry *abt_signature_lookup(const AbtSignature *signature,
                                              SymbolId head,
                                              uint32_t arity);

/* Binders whose names occur in the term.

     (AbtSignature HEAD (Fields field ...) BINDING)

   HEAD is a symbol or (Head atom ...), the closed atoms that begin every
   term of the entry; the fields follow them.  BINDING is

     (BindTelescope field (Scope scope ...) DECLARATIONS)
         field holds a list of declarations.  Each declares one name, bound
         in the declarations after it and in every scope.  DECLARATIONS is
         Names (every declaration is its name) or
         (Annotated HEAD name-index annotation-index): a declaration that is
         an expression beginning with HEAD has its name and its annotation
         at those element indices, and the annotation is in the scope of the
         earlier declarations only; any other declaration is its name.
     (BindPattern field (Scope scope ...))
         the distinct variable names occurring in field are bound in every
         scope.

   A scope is a field or (Each field position): argument position of each
   element of the list field.  Other fields are outside the binder.

   A signature set may contain one (AbtNames class ...) giving the
   variable names of the language:
     (Form HEAD)              an expression of HEAD's atoms and one string
     (SymbolInitial "A" "Z")  symbols whose first byte is in that range
     (SymbolPrefix "?")       symbols that begin with the text
     (StringInitial "A" "Z")  strings whose first byte is in that range
     Variables               identity-bearing logical variable atoms

   A binder's name is a logical variable, a symbol, a string, or an expression
   of symbols ending in one string, such as (var "X"). Fresh logical variables
   retain their presentation and receive private identities. Fresh nominal
   names keep their shape and replace trailing digits by a number.

   Named operations take terms in which binders carry their names. They are
   defined for signatures whose binding entries are all of these two kinds.
   Undeclared constructors are structural data with no introduced names; a
   declared binding constructor at an undeclared arity is malformed. Complete
   language admission belongs to the caller's language definition. */
bool abt_is_name(const AbtSignature *signature, const Atom *atom);
/* A telescope or pattern entry matching the head prefix and field count. */
const AbtSignatureEntry *abt_named_entry(const AbtSignature *signature, Atom *term);

/* Freshen binders of term against the free object names of the supplied
   substitution images, without applying the substitution itself. */
Atom *abt_avoid_capture(const AbtSignature *signature, Arena *arena, Atom *term,
                        Atom *const *values, size_t count);

/* The distinct free variable names of term, in first-occurrence order, as
   an expression; NULL when the term or signature is malformed. */
Atom *abt_free_names(const AbtSignature *signature, Arena *arena, Atom *term);

/* Simultaneous capture-avoiding substitution of free names.  bindings is
   an expression of (NAME VALUE) pairs with distinct names.  A binder is
   renamed only when its name occurs free in a value that is substituted
   inside its scope. Its private identity or fresh nominal spelling occurs
   nowhere in the term or the values. */
Atom *abt_substitute(const AbtSignature *signature, Arena *arena,
                     Atom *bindings, Atom *term);

/* Rename binders apart: a binder whose name occurs in the expression avoid,
   occurs free in term, or was already declared by a binder earlier in term
   gets a fresh name.  The result declares every name once, never a free
   name of term, and none of avoid. */
Atom *abt_rename_bound(const AbtSignature *signature, Arena *arena,
                       Atom *avoid, Atom *term);

/* Instantiate a declared binding term as data. Each logical-variable binder
   gets a private identity from the same allocator as Prime's `new`. Nominal
   binders are renamed away from all input and avoid names, retaining their
   presentation. Free names are unchanged; each binding occurrence has its own
   receipt, including repeated source names in separate scopes. The result is
   (AbtInstance TERM (AbtBindings (AbtBinding ordinal source target) ...)).
   Nominal freshness is relative to term and avoid; separate nominal instances
   must include earlier names in avoid when disjoint spellings are required. */
Atom *abt_instantiate(const AbtSignature *signature, Arena *arena,
                      Atom *avoid, Atom *term);
/* Expose two named binding trees to the indexed contextual matcher.
   The returned trees live under the extended depth only during matching.
   Both inputs must already be scoped for the fixed signature. */
bool abt_named_open_pair(const AbtSignature *named, const AbtSignature *fixed,
                         Arena *arena, Atom **left, Atom **right, uint64_t *depth);

/* Equality up to the names of binders.  Sets *equal; false when either
   term or the signature is malformed. */
bool abt_named_alpha_equal(const AbtSignature *signature, Arena *arena,
                           Atom *left, Atom *right, bool *equal);

/* Iterative, capture-avoiding operations over canonical (idx k) terms.
   Inputs must outlive the returned atom; unchanged subterms may be shared.
   NULL means malformed/cyclic ABT input or arithmetic overflow. */
Atom *abt_shift(const AbtSignature *signature, Arena *arena,
                int64_t delta, uint64_t cutoff, Atom *term);
Atom *abt_subst(const AbtSignature *signature, Arena *arena,
                uint64_t index, Atom *substitution, Atom *term);
/* Like substitution above; obtain the replacement at most once and only
 * if the variable occurs. Each use still weakens at its own binder depth. */
Atom *abt_subst_demand(const AbtSignature *signature, Arena *arena,
                       uint64_t index, Atom *(*force)(void *), void *context, Atom *term);
/* Remove a surrounding binder prefix in one traversal. `parameters` are
   free variable atoms in outer-to-inner parameter order, not argument data.
   Inner indices remain bound; outer indices decrease by `count`. */
Atom *abt_subst_vars(const AbtSignature *signature, Arena *arena,
                     Atom *const *parameters, CettaExprLen count, Atom *term);

/* Locally-nameless seams.  close replaces structurally equal occurrences of
   name with (idx depth); open performs the inverse replacement without the
   index decrement performed by substitution.  A key may be a bare symbol or
   quoted closed structural syntax. */
Atom *abt_close(const AbtSignature *signature, Arena *arena,
                Atom *name, Atom *term);
Atom *abt_open(const AbtSignature *signature, Arena *arena,
               Atom *fresh_name, Atom *term);

/* Introduce one surrounding binder in a mixed named/canonical syntax.
   Existing loose indices are shifted outward while occurrences structurally
   equal to name become the new index zero.  This single traversal is required
   so shifting existing indices and closing the selected name happen under the
   same binder-depth accounting. */
Atom *abt_bind(const AbtSignature *signature, Arena *arena,
               Atom *name, Atom *term);

/* subst for a language whose quotations are sealed code
   (atom_is_quotation), such as Prime's canonical lambda: it does not enter
   a quotation, which holds no reference to a binder and receives no
   substitution, except through the drop *@x of a quoted reference. */
Atom *abt_subst_sealed(const AbtSignature *signature, Arena *arena,
                       uint64_t index, Atom *substitution, Atom *term);
/* Abstract a subterm in a shared context. Compare its weakening at
   each binder depth, preserving constructor labels. Substitution of
   the original argument at index zero recovers the input term. */
Atom *abt_abstract_at(const AbtSignature *signature, Arena *arena, uint64_t ambient,
                     Atom *argument, Atom *term);

/* Invertible, capture-free structural presentation for errors, tools, and
   REPLs.  This is deliberately not a language's mixfix printer.  A binding
   constructor is represented as

     (ABTBind Head (Binders a0 ... aN) field0 ... fieldM)

   while non-binding structure is preserved.  print chooses deterministic
   names that do not occur in the canonical input; parse accepts alpha-renamed
   binders, resolves lexical shadowing innermost-first, and returns canonical
   de Bruijn syntax.  ABTBind is reserved within this presentation.  Both
   traversals are iterative and reject malformed, reserved-marker, or cyclic
   inputs. */
Atom *abt_print(const AbtSignature *signature, Arena *arena, Atom *term);
Atom *abt_parse(const AbtSignature *signature, Arena *arena, Atom *syntax);

/* Expand a written binder into ABTBind at its point of scope entry. Return
 * the original node when it is ordinary syntax. This keeps shadowing and
 * signature validation in the same iterative reader for every notation.
 * The expansion depends on the node and the context alone: a node that is
 * shared within one scope is expanded once. At depth zero a notation
 * may also recognize an already indexed binder with no written binders
 * inside. The final scope check still checks every index. */
typedef Atom *(*AbtNotation)(Arena *, Atom *, void *);
typedef bool (*AbtIndexedSyntax)(const Atom *);
Atom *abt_parse_notation(const AbtSignature *signature, Arena *arena, Atom *syntax,
                         AbtNotation expand, void *context, AbtIndexedSyntax indexed);

bool abt_scope_check(const AbtSignature *signature, uint64_t initial_depth,
                     Atom *term);
/* Terms outside all binders that a caller has seen before: in scope and free
 * of external notation. A term made from such parts is read without walking
 * through them again. LEARN reports each term that a scan finds to be one. */
typedef struct {
    bool (*known)(void *context, const Atom *term);
    void (*learn)(void *context, const Atom *term);
    void *context;
} AbtScopeMemo;
bool abt_scope_check_with(const AbtSignature *signature, Atom *term,
                          const AbtScopeMemo *memo);
/* Matching accepts parsed notation or, when that does not parse,
 * the original well-scoped operand. Never accept a free index. */
Atom *abt_parse_or_scoped(const AbtSignature *signature, Arena *arena, Atom *term,
                          const AbtScopeMemo *memo);
bool abt_alpha_eq(Atom *left, Atom *right);

bool abt_is_op(SymbolId id);
bool abt_op_data_arg(SymbolId id, uint32_t arg_index);

/* Neutral grounded syntax used by the differential gate and package
   elaborators.  The default-signature introspection form takes the explicit
   data capability AbtDefaultsV1.  None of these operations authorizes a
   checking judgment. */
Atom *abt_grounded_dispatch(Arena *arena, Atom *head,
                            Atom **args, uint32_t nargs);

#endif /* CETTA_ABT_H */
