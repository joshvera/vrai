use crate::graph::{Graph, Node};

fn related(source: &Node, target: &Node) -> Result<(), String> {
    // Check the observations against the actual matched endpoint, separately
    // from looking up the projected state. History is not a driver observation.
    if source.state.counts != target.state.counts || source.state.total != target.state.total {
        return Err("store observation mismatch".into());
    }
    if source.state.delivered != target.state.delivered {
        return Err("delivered history mismatch".into());
    }
    if target.exact && !source.exact {
        return Err("State::exact_tally implication failed".into());
    }
    Ok(())
}

pub fn compare(system: &Graph, server: &Graph) -> Result<(), String> {
    // No pair is chosen afresh along a path. The full image determines exactly
    // one target node. Check depth zero before considering any transition.
    for start in system.nodes.iter().take(system.starts) {
        let image = start.state.image();
        let Some(target) = server.nodes.iter().take(server.starts).find(|node| node.state == image)
        else {
            return Err(format!(
                "unmatched start\nprefix[0] reset\nsystem {:?}\nrequired server {image:?}",
                start.state
            ));
        };
        related(start, target).map_err(|reason| {
            format!(
                "{reason}\nprefix[0] reset\nsystem {:?}\nserver {:?}",
                start.state, target.state
            )
        })?;
    }
    // Each newly reached pair is checked on its incoming edge, before the
    // next breadth-first layer. First discovery supplies a shortest prefix.
    for (id, node) in system.nodes.iter().enumerate() {
        let from = *server.ids.get(&node.state.image()).ok_or("missing server image")?;
        let target = &server.nodes[from];
        for &(event, to) in &node.edges {
            let after = &system.nodes[to];
            let image = after.state.image();
            let result = match event.mapped()? {
                None if image != target.state => Err(format!("silent {event} changed image")),
                None => related(after, target),
                Some(submit) => {
                    let matched = target.edges.iter().find(|(label, next)| {
                        *label == submit && server.nodes[*next].state == image
                    });
                    match matched {
                        Some((_, next)) => related(after, &server.nodes[*next]),
                        None => Err(format!("missing {submit} edge to required image")),
                    }
                }
            };
            if let Err(reason) = result {
                let mut prefix = system.prefix(id);
                prefix.push(event);
                let path = prefix.iter().map(ToString::to_string).collect::<Vec<_>>().join(" ");
                return Err(format!(
                    "{reason}\nprefix[{}] {path}\nsystem {:?} -> {:?}\nserver {:?} -> required {image:?}",
                    prefix.len(),
                    node.state,
                    after.state,
                    target.state
                ));
            }
        }
    }
    Ok(())
}
