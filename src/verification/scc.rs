use crate::abstraction::Graph;

/// Structural SCCs are candidates only: labels can admit impossible transitions.
/// `admitted` contains one entry per graph node. Reachability is computed before
/// restricting to these nodes, so excluded prefix nodes do not hide a suffix.
pub fn components(graph: &Graph, admitted: &[bool], reachable_only: bool) -> Vec<Vec<usize>> {
    filtered(graph, admitted, reachable_only, |_| true)
}

pub(super) fn filtered(
    graph: &Graph,
    admitted: &[bool],
    reachable_only: bool,
    keep: impl Fn(usize) -> bool,
) -> Vec<Vec<usize>> {
    let n = graph.nodes().len();
    let mut forward = vec![Vec::new(); n];
    let mut reverse = vec![Vec::new(); n];
    for (i, edge) in graph.edges().iter().enumerate() {
        if !keep(i) {
            continue;
        }
        // Explicitly empty references cannot cover a concrete transition.
        if matches!(&edge.transitions, crate::abstraction::TransitionSelection::Only(ids) if ids.is_empty())
        {
            continue;
        }
        forward[edge.from.0].push(edge.to.0);
        reverse[edge.to.0].push(edge.from.0);
    }
    // Reachability is through the full graph, not only the goal-avoiding suffix.
    let mut reachable = vec![!reachable_only; n];
    let mut todo: Vec<_> = graph.initial_nodes().map(|(id, _)| id.0).collect();
    while let Some(id) = todo.pop() {
        if reachable[id] {
            continue;
        }
        reachable[id] = true;
        todo.extend(forward[id].iter().copied());
    }
    let enabled: Vec<_> = admitted
        .iter()
        .zip(reachable)
        .map(|(&a, r)| a && r)
        .collect();
    let mut seen = vec![false; n];
    let mut order = Vec::new();
    for root in 0..n {
        if !enabled[root] || seen[root] {
            continue;
        }
        let mut stack = vec![(root, false)];
        while let Some((id, finished)) = stack.pop() {
            if finished {
                order.push(id);
                continue;
            }
            if seen[id] {
                continue;
            }
            seen[id] = true;
            stack.push((id, true));
            for &next in forward[id].iter().rev() {
                if enabled[next] && !seen[next] {
                    stack.push((next, false));
                }
            }
        }
    }
    seen.fill(false);
    let mut result = Vec::new();
    for root in order.into_iter().rev() {
        if seen[root] {
            continue;
        }
        let mut component = Vec::new();
        let mut stack = vec![root];
        seen[root] = true;
        while let Some(id) = stack.pop() {
            component.push(id);
            for &next in &reverse[id] {
                if enabled[next] && !seen[next] {
                    seen[next] = true;
                    stack.push(next);
                }
            }
        }
        component.sort_unstable();
        result.push(component);
    }
    result.sort();
    result
}

pub fn cyclic(graph: &Graph, component: &[usize]) -> bool {
    component.len() > 1 || component.first().is_some_and(|&id| graph.edges().iter().any(|e|
        e.from.0 == id && e.to.0 == id && !matches!(&e.transitions, crate::abstraction::TransitionSelection::Only(ids) if ids.is_empty())))
}
