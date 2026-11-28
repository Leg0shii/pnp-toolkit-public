# Glue from the generic free-trace theorem `free_main` to the desk statement, one template per statement shape.
#
# free_main (hc) (t : List (BitVec rows))
#     (h : forall j (hj : j < t.length), exists u in baseS ++ t.take j, exists v in baseS ++ t.take j,
#          t[j] = u &&& v or t[j] = u ||| v)
#     (ht : target in t) : n + 1 <= t.length
# where baseS = [0, ones] ++ base words (statement layout).
from . import emit


def glue(I, sh, statement, kw):
    shape = sh['shape']
    b = len(I.base_s)
    kw = dict(kw)
    kw['STATEMENT'] = statement
    if shape == 'exlist':
        # not exists x1, x1.length = b + n /\ take b x1 = base /\ x1.getD (b + n - 1) 0 = target /\ (0 :: x1).Nodup
        #   /\ forall x2, 0 < x2 -> x2 < n + 1 -> x1.getD (b - 1 + x2) 0 = ones \/ exists operands in take (b - 1 + x2) x1
        kw.update(LEN=b + I.n, B=b, B1=b - 1, NM1=I.n - 1)
        return emit.sub(emit.rd('shapes/exlist.lean'), **kw)
    if shape in ('mem_len_fin', 'forall_notin', 'one_extra_fin'):
        # mem_len_fin  (L-meta-3188): forall t, target in base ++ t -> (forall i : Fin t.length, t.get i notin .. /\
        #                             t.get i != 0 /\ t.get i != -1 /\ exists operands ..) -> n + 1 <= t.length
        # forall_notin (L-meta-2778): forall t, t.length <= n -> (forall j hj, t[j] notin .. /\ exists operands ..)
        #                             -> target notin [0, ones, base..] ++ t
        # one_extra_fin (L-meta-4881): forall x1 in [w], forall t, target in (base ++ [x1]) ++ t ->
        #                             (forall i : Fin t.length, exists operands ..) -> n + 1 <= t.length
        # The sub-terms of the desk statement (base list, target) are found by unification (shape_gen hc _ _ ..).
        kw.update(N1=I.n + 1)
        return emit.sub(emit.rd('shapes/%s.lean' % shape), **kw)
    if shape == 'adjor':
        # (L-meta-7439/7441/7443/7445): base x1 ++ first word x3, plus three adjustable words x4 i = x2[i] ||| (an
        # earlier word); a trace of len steps.  Every x4 i is one OR step from the base (x2 words are inputs), added
        # to the laid-out trace when it first becomes available: at most len + 3 = n steps (adj_key).
        kw.update(LEN=sh['len'])
        assert sh['len'] + 3 == I.n
        return emit.sub(emit.rd('shapes/adjor.lean'), **kw)
    if shape == 'second_gate_fin':
        # (L-meta-4883, 4881): forall x1 in [second gate words], forall t, target in (base ++ [x1]) ++ t ->
        #   (forall i : Fin t.length, exists operands ..) -> n <= t.length
        # Every listed x1 is one AND/OR step from 0, ones and the base words (checked by the kernel), so x1 :: t
        # is a trace from the base alone; the certificate is the one for the base with gate_bound = n.
        kw.update(GATE2=emit.bitvec_list(sh['second_gates'], I.rows))
        return emit.sub(emit.rd('shapes/second_gate_fin.lean'), **kw)
    if shape == 'foldl_second':
        # (L-meta-4994): forall (x1 : Fin 9) (prog : List (Bool x Nat x Nat)) (x3 : Nat), the word list obtained by
        # folding the program over 0 :: allOnes :: inputs ++ [g1, g1 ||| input x1] has the target at position x3
        # -> n <= prog.length.   g1 = the first gate (an OR of two inputs); certificate: base = inputs + g1, bound n.
        fg = I.cfg['first_gate']
        assert isinstance(fg, dict) and fg['op'] == 'or'
        kw.update(INPUTSW=emit.bitvec_list(I.cfg['inputs'], I.rows), A0=fg['args'][0], A1=fg['args'][1],
                  NIN=len(I.cfg['inputs']))
        return emit.sub(emit.rd('shapes/foldl_second.lean'), **kw)
    if shape == 'circuit_mono':
        # (L-meta-4996, 4998, 5000): forall C : Circuit, C.gates.length = n -> Monotone2 C -> C.output = b + n - 1 ->
        #   (extra hypothesis) -> (first-gate case hypothesis) -> (forall a in edge rows, C.eval (inputs a ++
        #   [first gate value]) = true) -> not forall a in independent rows, ... = false.
        # Rows are bit masks over the inputs, in the order of the canonical layout (one-rows, then zero-rows).
        # Column words of the gate wires form a free AND/OR trace over the base words (ofBools, wires_spec,
        # gate_col); the two extra hypotheses are not used.
        fg = I.cfg['first_gate']
        assert isinstance(fg, dict) and fg['op'] == 'or' and I.identity_layout
        E, Nr = sh['one_rows'], sh['zero_rows']
        nin = len(I.cfg['inputs'])
        for i in range(nin):
            w = sum(((a >> i) & 1) << r for r, a in enumerate(E + Nr))
            assert w == I.cfg['inputs'][i], 'rows do not match the input words'
        kw.update(NIN=nin, A0=fg['args'][0], A1=fg['args'][1], EROWS=emit.nat_list(E), NROWS=emit.nat_list(Nr),
                  B=b, OUT=b + I.n - 1, NM1=I.n - 1)
        return emit.sub(emit.rd('shapes/circuit_mono.lean'), **kw)
    if shape == 'triples_last':
        # (L-meta-4819): forall prog : List (word x word x word), prog.length = n -> (four side conditions, unused)
        #   -> (forall i : Fin, both operands in X ++ earlier results /\ result = and / or) ->
        #   last result != target.   X = any list of words from 0, ones and the base (kernel-checked).
        return emit.sub(emit.rd('shapes/triples_last.lean'), **kw)
    if shape == 'circuit_bv':
        # (L-meta-5130): base words x1 (statement layout = canonical layout), second gate x6 from a computed list
        # of candidates (kernel-checked: each is one AND/OR step from 0, ones and the base), forall Monotone2
        # circuits C with smin <= size <= n - 1: not forall rows r : Fin rows,
        #   C.eval ((x1 ++ [x6]).map (getLsbD r)) = target.getLsbD r.      Any output wire.
        # Reuses the generic lemmas of circuit_mono.lean (freeN_main, ofBools, wires_spec, gate_col).
        assert I.identity_layout, 'circuit_bv needs the statement in canonical layout'
        core = emit.rd('shapes/circuit_mono.lean')
        i1 = core.index('def inpOf')
        i2 = core.index('theorem gate_col')
        i3 = core.index('theorem circ_trace')
        kw.update(B=b, B1=b + 1, NM1=I.n - 1, SMIN=sh.get('min_size', 0))
        return emit.sub(core[:i1] + core[i2:i3] + emit.rd('shapes/circuit_bv.lean'), **kw)
    if shape in ('fn_mono', 'fn_nonot2', 'fn_nonot_and'):
        # Circuit-level statements "no circuit of the class with <= n gates computes F on every assignment", with
        # the inputs given as a list expression over an assignment x (negated inputs, fixed gates, permuted wires)
        # and ANY output wire.  The rows are assignments chosen by the config (one_rows / zero_rows = values of
        # the row variable a; inp_defs defines inpOf a : List Bool); the kernel checks that the input columns are
        # base words and that F's column is the target.  Common part: circuit_any.lean (rows, colOf, circ_any).
        #   fn_mono   (L-meta-4663): Monotone2 C -> C.size = n -> Q1 C -> exists x, C.eval (inp x) != F x
        #   fn_nonot2 (L-meta-3969): FanInTwo C -> C.size = n -> (no NOT gate: countP .. = 0) -> Q1 C -> Q2 C ->
        #             (forall x, C.eval (inp false x) = F0 x) -> exists x, C.eval (inp true x) != F1 x
        #   fn_nonot_and (L-meta-4284): G : List Gate of length n - 1, FanInTwo, no NOT gate, two wires o1 o2
        #             (three unused conditions) -> exists x, (wire o1 && wire o2) != F x.   The AND is appended to
        #             G as gate number n, so the certificate is the one for n gates.
        assert I.identity_layout, '%s needs the rows in canonical order (one-rows first)' % shape
        core = emit.rd('shapes/circuit_mono.lean')
        i1 = core.index('def inpOf')
        i2 = core.index('theorem gate_col')
        i3 = core.index('theorem circ_trace')
        kw.update(B=b, NIN=sh['nin'], EROWS=emit.nat_list(sh['one_rows']), NROWS=emit.nat_list(sh['zero_rows']),
                  NM1=I.n - 1)
        for k, v in sh.get('subst', {}).items():
            kw[k] = v
        mid = emit.rd('shapes/circuit_any.lean').replace('@@INPDEFS@@', sh['inp_defs']).replace('@@GATECOL@@',
                                                                                                core[i2:i3])
        return emit.sub(core[:i1] + mid + emit.rd('shapes/%s.lean' % shape), **kw)
    raise SystemExit('unknown statement shape %r' % shape)
